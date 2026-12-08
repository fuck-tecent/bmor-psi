import Mathlib
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianArithmetic
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianCharacters
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianPNT
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianSiegelWalfisz
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianBilinearBV

/-!
# Bombieri–Vinogradov Theorems on `ℤ[i]`

This file proves the Gaussian Bombieri–Vinogradov theorems required for Chen's theorem on `ℤ[i]`:
1. Gaussian Vaughan identity and Type I congruence error estimates via `congruence_disk_card`.
2. Uniform Siegel–Walfisz character sum bounds for `gLambda` and unweighted primary primes.
3. Gaussian Bombieri–Vinogradov for `gLambda` (`gaussian_bv_gLambda`), log-weighted primes
   (`gaussian_bv_primeBall_log`), and unweighted prime counts (`gaussian_bv_primeBall_count`).
4. Bilinear Bombieri–Vinogradov for Chen's triple-prime set `B̃` (`gaussian_bv_chen_bilinear`).
-/

namespace GaussianChen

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
private lemma sum_add7 {ι : Type*} (s : Finset ι) (f1 f2 f3 f4 f5 f6 f7 : ι → ℝ) :
    ∑ x ∈ s, (f1 x + f2 x + f3 x + f4 x + f5 x + f6 x + f7 x) =
      ∑ x ∈ s, f1 x + ∑ x ∈ s, f2 x + ∑ x ∈ s, f3 x + ∑ x ∈ s, f4 x +
      ∑ x ∈ s, f5 x + ∑ x ∈ s, f6 x + ∑ x ∈ s, f7 x := by
  simp only [Finset.sum_add_distrib]

/-- Helper: if a prime divides a prime, they are associated. -/
private lemma assoc_of_prime_dvd_prime {p q : GaussianInt} (hp : Prime p) (hq : Prime q)
    (hdvd : p ∣ q) : Associated p q := by
  rcases hdvd with ⟨c, hc⟩
  have hcu : IsUnit c := (hq.irreducible.isUnit_or_isUnit hc).resolve_left hp.not_unit
  exact ⟨hcu.unit, by rw [IsUnit.unit_spec, ← hc]⟩

/-- Helper: multiplying by a unit preserves `IsCoprime`. -/
private lemma isCoprime_unit_mul_left_iff {u x d : GaussianInt} (hu : IsUnit u) :
    IsCoprime (u * x) d ↔ IsCoprime x d := by
  constructor
  · intro h; exact h.of_mul_left_right
  · intro h
    rcases hu with ⟨u', rfl⟩
    have hu_cop : IsCoprime (u' : GaussianInt) d :=
      ⟨(u'⁻¹ : GaussianIntˣ).val, 0, by simp⟩
    exact hu_cop.mul_left h

/-- Helper: coprimality passes to divisors. -/
private lemma isCoprime_of_dvd_left {x y d : GaussianInt} (hxy : x ∣ y) (hy : IsCoprime y d) :
    IsCoprime x d := by
  rcases hxy with ⟨c, rfl⟩
  exact hy.of_mul_left_left

/-- Helper: cancel a nonzero common left factor from `Associated`. -/
private lemma assoc_cancel_left {a b c : GaussianInt} (ha : a ≠ 0) (h : Associated (a * b) (a * c)) :
    Associated b c := by
  rcases h with ⟨u, hu⟩
  exact ⟨u, mul_left_cancel₀ ha (by linear_combination hu)⟩

/-- Helper: cancel a nonzero common right factor from `Associated`. -/
private lemma assoc_cancel_right {a b c : GaussianInt} (hc : c ≠ 0) (h : Associated (a * c) (b * c)) :
    Associated a b := by
  rcases h with ⟨u, hu⟩
  exact ⟨u, mul_right_cancel₀ hc (by linear_combination hu)⟩

/-- Helper: `(primaryUnit_isUnit z).unit⁻¹.val * primaryUnit z = 1`. -/
private lemma primaryUnit_inv_mul (z : GaussianInt) :
    (primaryUnit_isUnit z).unit⁻¹.val * primaryUnit z = 1 := by
  simpa using Units.inv_mul (primaryUnit_isUnit z).unit

/-- Helper: `(primaryUnit_isUnit z).unit⁻¹.val * (primaryUnit_isUnit z).unit.val = 1`. -/
private lemma primaryUnit_inv_mul_unit (z : GaussianInt) :
    (primaryUnit_isUnit z).unit⁻¹.val * (primaryUnit_isUnit z).unit.val = 1 :=
  Units.inv_mul (primaryUnit_isUnit z).unit

/-- Real Möbius coprimality indicator on `ℤ[i]`. -/
lemma gMu_coprime_indicator_real {m r : GaussianInt} (hm : m ≠ 0) (hr : r ≠ 0) :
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
    ∃ C : ℝ, 0 < C ∧ ∀ z : GaussianInt, z ≠ 0 →
      (gTau z : ℝ) ≤ C * (gnorm z : ℝ) ^ (1 / 8 : ℝ) := by
  let Psmall : Finset GaussianInt := gPrimaryPrimes 255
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
lemma coprime_primaryBall_card_approx (Y : ℕ) {d : GaussianInt} (hd : IsPrimary d) :
    |(4 / (gPhi d : ℝ)) * (((gPrimaryBall Y).filter (fun k => IsCoprime k d)).card : ℝ) -
      Real.pi * (Y : ℝ) / (gnorm d : ℝ)| ≤
      ((gTau d : ℝ) / (gPhi d : ℝ)) * (10 * Real.sqrt (Y : ℝ) + 30) := by
  have hd0 : d ≠ 0 := isPrimary_ne_zero hd
  have hphi_pos : (0 : ℝ) < (gPhi d : ℝ) := by exact_mod_cast gPhi_pos hd0
  have h4card : 4 * (((gPrimaryBall Y).filter (fun k => IsCoprime k d)).card : ℝ) =
      ∑ g ∈ gDivisors d, (gMu g : ℝ) * (((gBallPos Y).filter (fun z => g ∣ z)).card : ℝ) := by
    have hbij : ((gBallPos Y).filter (fun z => IsCoprime z d)).card =
        4 * ((gPrimaryBall Y).filter (fun k => IsCoprime k d)).card := by
      have hprod : ((gUnits ×ˢ (gPrimaryBall Y).filter (fun k => IsCoprime k d))).card =
          4 * ((gPrimaryBall Y).filter (fun k => IsCoprime k d)).card := by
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
    have hcast : (4 : ℝ) * (((gPrimaryBall Y).filter (fun k => IsCoprime k d)).card : ℝ) =
        (((gBallPos Y).filter (fun z => IsCoprime z d)).card : ℝ) := by
      exact_mod_cast hbij.symm
    rw [hcast, hsum1, hsum2, hsum3]
  have hmain : Real.pi * (Y : ℝ) * ((gPhi d : ℝ) / (gnorm d : ℝ)) =
      ∑ g ∈ gDivisors d, (gMu g : ℝ) * (Real.pi * (Y : ℝ) / (gnorm g : ℝ)) := by
    rw [← sum_gDivisors_gMu_div_gnorm hd0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => by ring
  have hdiff_eq : (4 / (gPhi d : ℝ)) * (((gPrimaryBall Y).filter (fun k => IsCoprime k d)).card : ℝ) -
      Real.pi * (Y : ℝ) / (gnorm d : ℝ) =
      (1 / (gPhi d : ℝ)) * ∑ g ∈ gDivisors d,
        (gMu g : ℝ) * ((((gBallPos Y).filter (fun z => g ∣ z)).card : ℝ) -
          Real.pi * (Y : ℝ) / (gnorm g : ℝ)) := by
    have h1 : (4 / (gPhi d : ℝ)) * (((gPrimaryBall Y).filter (fun k => IsCoprime k d)).card : ℝ) =
        (1 / (gPhi d : ℝ)) * (4 * (((gPrimaryBall Y).filter (fun k => IsCoprime k d)).card : ℝ)) := by ring
    have h2 : Real.pi * (Y : ℝ) / (gnorm d : ℝ) =
        (1 / (gPhi d : ℝ)) * (Real.pi * (Y : ℝ) * ((gPhi d : ℝ) / (gnorm d : ℝ))) := by
      field_simp [hphi_pos.ne']
    rw [h1, h2, h4card, hmain, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun g _ => by ring
  rw [hdiff_eq, abs_mul, abs_of_pos (one_div_pos.2 hphi_pos)]
  have hsum_abs : |∑ g ∈ gDivisors d, (gMu g : ℝ) *
      ((((gBallPos Y).filter (fun z => g ∣ z)).card : ℝ) - Real.pi * (Y : ℝ) / (gnorm g : ℝ))| ≤
      (gTau d : ℝ) * (10 * Real.sqrt (Y : ℝ) + 30) := by
    calc |∑ g ∈ gDivisors d, (gMu g : ℝ) *
          ((((gBallPos Y).filter (fun z => g ∣ z)).card : ℝ) - Real.pi * (Y : ℝ) / (gnorm g : ℝ))|
        ≤ ∑ g ∈ gDivisors d, |(gMu g : ℝ) *
            ((((gBallPos Y).filter (fun z => g ∣ z)).card : ℝ) - Real.pi * (Y : ℝ) / (gnorm g : ℝ))| :=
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
            have h0 : (0 : GaussianInt) ∈ (gBall Y).filter (fun z => g ∣ z - 0) :=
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
              Real.pi * (Y : ℝ) / (gnorm g : ℝ)| ≤ 10 * Real.sqrt (Y : ℝ) + 30 := by
            rw [abs_le] at hdisk ⊢
            constructor <;> linarith only [hdisk.1, hdisk.2, hsqrt_le]
          rw [abs_mul]
          calc |(gMu g : ℝ)| * |(((gBallPos Y).filter (fun z => g ∣ z)).card : ℝ) -
                Real.pi * (Y : ℝ) / (gnorm g : ℝ)|
              ≤ 1 * (10 * Real.sqrt (Y : ℝ) + 30) :=
                mul_le_mul hmu_le hdiff_le (abs_nonneg _) zero_le_one
            _ = 10 * Real.sqrt (Y : ℝ) + 30 := one_mul _
      _ = (gTau d : ℝ) * (10 * Real.sqrt (Y : ℝ) + 30) := by
          rw [Finset.sum_const, nsmul_eq_mul]; rfl
  calc (1 / (gPhi d : ℝ)) * |∑ g ∈ gDivisors d, (gMu g : ℝ) *
        ((((gBallPos Y).filter (fun z => g ∣ z)).card : ℝ) - Real.pi * (Y : ℝ) / (gnorm g : ℝ))|
      ≤ (1 / (gPhi d : ℝ)) * ((gTau d : ℝ) * (10 * Real.sqrt (Y : ℝ) + 30)) :=
        mul_le_mul_of_nonneg_left hsum_abs (by positivity)
    _ = ((gTau d : ℝ) / (gPhi d : ℝ)) * (10 * Real.sqrt (Y : ℝ) + 30) := by ring

/-- Congruence lattice count over `gUnits × gPrimaryBall Y` for `d ∣ a - u * m * k`. -/
lemma cong_primaryBall_card_approx (Y : ℕ) {d m a : GaussianInt}
    (hd : IsPrimary d) (hmd : IsCoprime m d) :
    |(((gUnits ×ˢ gPrimaryBall Y).filter (fun p => d ∣ a - p.1 * m * p.2)).card : ℝ) -
      Real.pi * (Y : ℝ) / (gnorm d : ℝ)| ≤
      10 * Real.sqrt ((Y : ℝ) / (gnorm d : ℝ)) + 30 := by
  have hd0 : d ≠ 0 := isPrimary_ne_zero hd
  have hum : IsUnit (gModMk d m) := isUnit_gModMk_iff.2 hmd
  obtain ⟨b, hb⟩ := gModMk_surjective d ((hum.unit⁻¹ : (GMod d)ˣ) * gModMk d a)
  have hiff : ∀ u k : GaussianInt, d ∣ a - u * m * k ↔ d ∣ u * k - b := by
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
      if d ∣ (0 : GaussianInt) - b then 1 else 0 := by
    by_cases h0d : d ∣ (0 : GaussianInt) - b
    · rw [if_pos h0d]
      have h0 : (0 : GaussianInt) ∈ (gBall Y).filter (fun z => d ∣ z - b) :=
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
  by_cases h0d : d ∣ (0 : GaussianInt) - b
  · rw [if_pos h0d] at hdiff01
    constructor <;> linarith only [hdisk.1, hdisk.2, hdiff01]
  · rw [if_neg h0d] at hdiff01
    constructor <;> linarith only [hdisk.1, hdisk.2, hdiff01]

/-- Difference between congruence count and principal main term on `gPrimaryBall Y`. -/
lemma cong_sub_main_card_bound (Y : ℕ) {d m a : GaussianInt}
    (hd : IsPrimary d) (hmd : IsCoprime m d) :
    |(((gUnits ×ˢ gPrimaryBall Y).filter (fun p => d ∣ a - p.1 * m * p.2)).card : ℝ) -
      (4 / (gPhi d : ℝ)) * (((gPrimaryBall Y).filter (fun k => IsCoprime k d)).card : ℝ)| ≤
      (10 * Real.sqrt ((Y : ℝ) / (gnorm d : ℝ)) + 30) +
        ((gTau d : ℝ) / (gPhi d : ℝ)) * (10 * Real.sqrt (Y : ℝ) + 30) := by
  have h1 := cong_primaryBall_card_approx Y hd hmd (a := a)
  have h2 := coprime_primaryBall_card_approx Y hd
  have htri : |((((gUnits ×ˢ gPrimaryBall Y).filter (fun p => d ∣ a - p.1 * m * p.2)).card : ℝ) -
        Real.pi * (Y : ℝ) / (gnorm d : ℝ)) -
        ((4 / (gPhi d : ℝ)) * (((gPrimaryBall Y).filter (fun k => IsCoprime k d)).card : ℝ) -
          Real.pi * (Y : ℝ) / (gnorm d : ℝ))| ≤
      |(((gUnits ×ˢ gPrimaryBall Y).filter (fun p => d ∣ a - p.1 * m * p.2)).card : ℝ) -
        Real.pi * (Y : ℝ) / (gnorm d : ℝ)| +
      |(4 / (gPhi d : ℝ)) * (((gPrimaryBall Y).filter (fun k => IsCoprime k d)).card : ℝ) -
        Real.pi * (Y : ℝ) / (gnorm d : ℝ)| := abs_sub _ _
  have heq : ((((gUnits ×ˢ gPrimaryBall Y).filter (fun p => d ∣ a - p.1 * m * p.2)).card : ℝ) -
        Real.pi * (Y : ℝ) / (gnorm d : ℝ)) -
      ((4 / (gPhi d : ℝ)) * (((gPrimaryBall Y).filter (fun k => IsCoprime k d)).card : ℝ) -
        Real.pi * (Y : ℝ) / (gnorm d : ℝ)) =
      (((gUnits ×ˢ gPrimaryBall Y).filter (fun p => d ∣ a - p.1 * m * p.2)).card : ℝ) -
        (4 / (gPhi d : ℝ)) * (((gPrimaryBall Y).filter (fun k => IsCoprime k d)).card : ℝ) := by ring
  rw [heq] at htri
  linarith only [htri, h1, h2]

/-- Difference between log-weighted congruence sum and principal main term on `gPrimaryBall Y`. -/
lemma cong_sub_main_log_bound (Y : ℕ) {d m a : GaussianInt}
    (hd : IsPrimary d) (hmd : IsCoprime m d) :
    |(∑ p ∈ (gUnits ×ˢ gPrimaryBall Y).filter (fun p => d ∣ a - p.1 * m * p.2),
        Real.log (gnorm p.2 : ℝ)) -
      (4 / (gPhi d : ℝ)) * ∑ k ∈ (gPrimaryBall Y).filter (fun k => IsCoprime k d),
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
    (4 / (gPhi d : ℝ)) * (((gPrimaryBall n).filter (fun k => IsCoprime k d)).card : ℝ)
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
  have hS2 : (4 / (gPhi d : ℝ)) * ∑ k ∈ (gPrimaryBall Y).filter (fun k => IsCoprime k d),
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
def vaughanA (U : ℕ) (m : GaussianInt) : ℝ :=
  ∑ e ∈ (gDivisors m).filter (fun e => gnorm e ≤ U), (gMu e : ℝ)

/-- Vaughan Type I_2 coefficient `c_{U,V}(m) = ∑_{ef = m, N(e) ≤ U, N(f) ≤ V} μ(e) Λ(f)`. -/
def vaughanC (U V : ℕ) (m : GaussianInt) : ℝ :=
  ∑ e ∈ (gDivisors m).filter (fun e => gnorm e ≤ U ∧ gnorm (primary (m / e)) ≤ V),
    (gMu e : ℝ) * gLambda (primary (m / e))

lemma abs_vaughanA_le (U : ℕ) (m : GaussianInt) :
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

lemma abs_vaughanC_le (U V : ℕ) {m : GaussianInt} (hm : m ≠ 0) :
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
private lemma gnorm_eq_mul_cofactor {z d : GaussianInt} (hd : d ∈ gDivisors z) :
    gnorm z = gnorm d * gnorm (primary (z / d)) := by
  rw [← gnorm_primary z, ← primary_mul_cofactor hd, gnorm_primary, gnorm_mul]

/-- Helper: for `m ∈ gDivisors z` and `e ∈ gDivisors m`, `primary (primary (z / e) / primary (m / e)) = primary (z / m)`. -/
private lemma cofactor_quot_eq {z m e : GaussianInt} (hm : m ∈ gDivisors z) (he : e ∈ gDivisors m) :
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
theorem gaussian_vaughan_identity {U V : ℕ} (hU : 1 ≤ U) {z : GaussianInt}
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

/-- Type I_1 congruence error summed over `d ∈ (gPrimaryBall Q).filter (IsCoprime a)`. -/
lemma typeI_S1_bv_error {X Q U : ℕ} (hX : 2 ≤ X) (hQ : 1 ≤ Q) (hU : 1 ≤ U) (hUX : U ≤ X)
    (a : GaussianInt) :
    ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
      |(∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall X).filter (fun z => d ∣ a - u * z),
          ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U),
            (gMu m : ℝ) * Real.log (gnorm (primary (z / m)) : ℝ)) -
        (4 / (gPhi d : ℝ)) * ∑ z ∈ (gPrimaryBall X).filter (fun z => IsCoprime z d),
          ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U),
            (gMu m : ℝ) * Real.log (gnorm (primary (z / m)) : ℝ)| ≤
      (2 * Real.log ((X : ℝ) + 1) + 3) *
        (64000 * Real.sqrt (X : ℝ) * Real.sqrt (Q : ℝ) * Real.sqrt (U : ℝ) +
          12000 * (Q : ℝ) * (U : ℝ) +
          (800 * Real.sqrt (X : ℝ) * Real.sqrt (U : ℝ) + 600 * (U : ℝ)) *
            (20 * (Real.log (Q : ℝ) + 1)) ^ 4) := by
  have hlogX_nn : 0 ≤ Real.log ((X : ℝ) + 1) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X + 1))
  -- Rewrite both inner sums by factoring z = primary(m * k) with m ∈ gPrimaryBall U, k ∈ gPrimaryBall (X / N(m))
  have hper_d : ∀ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
      |(∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall X).filter (fun z => d ∣ a - u * z),
          ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U),
            (gMu m : ℝ) * Real.log (gnorm (primary (z / m)) : ℝ)) -
        (4 / (gPhi d : ℝ)) * ∑ z ∈ (gPrimaryBall X).filter (fun z => IsCoprime z d),
          ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U),
            (gMu m : ℝ) * Real.log (gnorm (primary (z / m)) : ℝ)| ≤
      (2 * Real.log ((X : ℝ) + 1) + 3) *
        ∑ m ∈ gPrimaryBall U,
          ((10 * Real.sqrt (((X / gnorm m : ℕ) : ℝ) / (gnorm d : ℝ)) + 30) +
            ((gTau d : ℝ) / (gPhi d : ℝ)) * (10 * Real.sqrt ((X / gnorm m : ℕ) : ℝ) + 30)) := by
    intro d hd_mem
    rcases Finset.mem_filter.1 hd_mem with ⟨hdb, had⟩
    have hdp : IsPrimary d := (mem_gPrimaryBall.1 hdb).1
    have hd0 : d ≠ 0 := isPrimary_ne_zero hdp
    have hL : ∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall X).filter (fun z => d ∣ a - u * z),
        ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U),
          (gMu m : ℝ) * Real.log (gnorm (primary (z / m)) : ℝ) =
        ∑ m ∈ (gPrimaryBall U).filter (fun m => IsCoprime m d),
          (gMu m : ℝ) * ∑ p ∈ (gUnits ×ˢ gPrimaryBall (X / gnorm m)).filter
            (fun p => d ∣ a - p.1 * m * p.2), Real.log (gnorm p.2 : ℝ) := by
      -- Bijection between {(u, z, m) | u ∈ gUnits, z ∈ gPrimaryBall X, d ∣ a - u*z, m ∈ gDivisors z, N(m) ≤ U}
      -- and {(m, (u, k)) | m ∈ gPrimaryBall U, IsCoprime m d, u ∈ gUnits, k ∈ gPrimaryBall (X/N(m)), d ∣ a - u*m*k}
      have h1 : ∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall X).filter (fun z => d ∣ a - u * z),
          ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U),
            (gMu m : ℝ) * Real.log (gnorm (primary (z / m)) : ℝ) =
          ∑ t ∈ ((gUnits ×ˢ (gPrimaryBall X).filter (fun z => True)).filter
            (fun p => d ∣ a - p.1 * p.2)).sigma (fun p => (gDivisors p.2).filter (fun m => gnorm m ≤ U)),
            (gMu t.2 : ℝ) * Real.log (gnorm (primary (t.1.2 / t.2)) : ℝ) := by
        rw [Finset.sum_sigma, Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [Finset.filter_true, ← Finset.sum_filter]
      have h2 : ∑ m ∈ (gPrimaryBall U).filter (fun m => IsCoprime m d),
          (gMu m : ℝ) * ∑ p ∈ (gUnits ×ˢ gPrimaryBall (X / gnorm m)).filter
            (fun p => d ∣ a - p.1 * m * p.2), Real.log (gnorm p.2 : ℝ) =
          ∑ s ∈ ((gPrimaryBall U).filter (fun m => IsCoprime m d)).sigma
            (fun m => (gUnits ×ˢ gPrimaryBall (X / gnorm m)).filter (fun p => d ∣ a - p.1 * m * p.2)),
            (gMu s.1 : ℝ) * Real.log (gnorm s.2.2 : ℝ) := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun m _ => by rw [Finset.mul_sum]
      rw [h1, h2]
      refine Finset.sum_bij
        (fun t _ => ⟨t.2, (t.1.1 * (primaryUnit_isUnit (t.2 * primary (t.1.2 / t.2))).unit.val, primary (t.1.2 / t.2))⟩)
        ?_ ?_ ?_ ?_
      · intro t ht
        rcases Finset.mem_sigma.1 ht with ⟨hp, hm⟩
        rcases Finset.mem_filter.1 hp with ⟨hprod, hdvd⟩
        rcases Finset.mem_product.1 hprod with ⟨hu, hz⟩
        have hzb := (Finset.mem_filter.1 hz).1
        rcases Finset.mem_filter.1 hm with ⟨hmd_div, hmU⟩
        have hmp := (mem_gDivisors.1 hmd_div).2.1
        have hm0 := isPrimary_ne_zero hmp
        have hzp := (mem_gPrimaryBall.1 hzb).1
        have hzX := (mem_gPrimaryBall.1 hzb).2
        have hu_unit := (mem_gUnits_iff t.1.1).1 hu
        let k := primary (t.1.2 / t.2)
        have hkp := (mem_gDivisors.1 (cofactor_mem_gDivisors hmd_div)).2.1
        have hmk : primary (t.2 * k) = t.1.2 := by
          rw [primary_mul_cofactor hmd_div, primary_eq_self hzp]
        have hmk_eq : (primaryUnit_isUnit (t.2 * k)).unit.val * (t.2 * k) = t.1.2 := by
          simpa [primary] using hmk
        have hu'_unit : IsUnit (t.1.1 * (primaryUnit_isUnit (t.2 * k)).unit.val) :=
          hu_unit.mul (primaryUnit_isUnit (t.2 * k)).unit.isUnit
        have hprod_eq : (t.1.1 * (primaryUnit_isUnit (t.2 * k)).unit.val) * t.2 * k = t.1.1 * t.1.2 := by
          rw [← hmk_eq]; ring
        have hmd_cop : IsCoprime t.2 d := by
          have hdvd_a : d ∣ a - t.1.1 * t.1.2 := hdvd
          have hm_dvd_z : t.2 ∣ t.1.2 := (mem_gDivisors.1 hmd_div).2.2
          have : IsCoprime (t.1.1 * t.1.2) d := by
            rcases hdvd_a with ⟨q, hq⟩
            have ha_eq : a = t.1.1 * t.1.2 + d * q := by linear_combination hq
            rw [ha_eq] at had
            exact (IsCoprime.add_mul_left_left_iff (y := d) (z := q)).1 (by simpa [mul_comm] using had)
          exact isCoprime_of_dvd_left hm_dvd_z this.of_mul_left_right
        have hk_norm : gnorm k ≤ X / gnorm t.2 := by
          rw [Nat.le_div_iff_mul_le ((gnorm_pos_iff t.2).2 hm0), mul_comm]
          rw [← gnorm_eq_mul_cofactor hmd_div]; exact hzX
        refine Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨mem_gPrimaryBall.2 ⟨hmp, hmU⟩, hmd_cop⟩,
          Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨(mem_gUnits_iff _).2 hu'_unit,
            mem_gPrimaryBall.2 ⟨hkp, hk_norm⟩⟩, by rw [hprod_eq]; exact hdvd⟩⟩
      · intro t1 ht1 t2 ht2 heq
        have hm_eq : t1.2 = t2.2 := by simpa using congrArg Sigma.fst heq
        have hsnd : (t1.1.1 * (primaryUnit_isUnit (t1.2 * primary (t1.1.2 / t1.2))).unit.val,
            primary (t1.1.2 / t1.2)) =
            (t2.1.1 * (primaryUnit_isUnit (t2.2 * primary (t2.1.2 / t2.2))).unit.val,
            primary (t2.1.2 / t2.2)) := by
          have := (Sigma.mk.inj_iff.1 heq).2
          simpa [hm_eq] using this
        have hk_eq : primary (t1.1.2 / t1.2) = primary (t2.1.2 / t2.2) := congrArg Prod.snd hsnd
        have hu_eq : t1.1.1 * (primaryUnit_isUnit (t1.2 * primary (t1.1.2 / t1.2))).unit.val =
            t2.1.1 * (primaryUnit_isUnit (t2.2 * primary (t2.1.2 / t2.2))).unit.val := congrArg Prod.fst hsnd
        rcases Finset.mem_sigma.1 ht1 with ⟨hp1, hm1⟩
        rcases Finset.mem_sigma.1 ht2 with ⟨hp2, hm2⟩
        have hz1p := (mem_gPrimaryBall.1 (Finset.mem_filter.1 (Finset.mem_product.1 (Finset.mem_filter.1 hp1).1).2).1).1
        have hz2p := (mem_gPrimaryBall.1 (Finset.mem_filter.1 (Finset.mem_product.1 (Finset.mem_filter.1 hp2).1).2).1).1
        have hz_eq : t1.1.2 = t2.1.2 := by
          have h1 := primary_mul_cofactor (Finset.mem_filter.1 hm1).1
          have h2 := primary_mul_cofactor (Finset.mem_filter.1 hm2).1
          rw [primary_eq_self hz1p] at h1
          rw [primary_eq_self hz2p] at h2
          rw [← h1, ← h2, hk_eq, hm_eq]
        have hu1_eq : t1.1.1 = t2.1.1 := by
          rw [hk_eq, hm_eq] at hu_eq
          exact mul_right_cancel₀ (primaryUnit_isUnit _).unit.ne_zero hu_eq
        rcases t1 with ⟨⟨u1, z1⟩, m1⟩
        rcases t2 with ⟨⟨u2, z2⟩, m2⟩
        simp only at hm_eq hz_eq hu1_eq
        subst hm_eq; subst hz_eq; subst hu1_eq; rfl
      · intro s hs
        rcases Finset.mem_sigma.1 hs with ⟨hmf, hpf⟩
        rcases Finset.mem_filter.1 hmf with ⟨hmb, _⟩
        rcases mem_gPrimaryBall.1 hmb with ⟨hmp, hmU⟩
        rcases Finset.mem_filter.1 hpf with ⟨hpr, hdvd⟩
        rcases Finset.mem_product.1 hpr with ⟨hu, hk⟩
        rcases mem_gPrimaryBall.1 hk with ⟨hkp, hk_norm⟩
        have hu_unit := (mem_gUnits_iff s.2.1).1 hu
        have hm0 := isPrimary_ne_zero hmp
        have hk0 := isPrimary_ne_zero hkp
        let z := primary (s.1 * s.2.2)
        have hz0 : z ≠ 0 := isPrimary_ne_zero (isPrimary_primary (mul_ne_zero hm0 hk0))
        have hzp : IsPrimary z := isPrimary_primary (mul_ne_zero hm0 hk0)
        have hzX : gnorm z ≤ X := by
          rw [gnorm_primary, gnorm_mul, mul_comm]
          exact (Nat.le_div_iff_mul_le ((gnorm_pos_iff s.1).2 hm0)).1 hk_norm
        have hmd_div : s.1 ∈ gDivisors z :=
          mem_gDivisors.2 ⟨hz0, hmp, by rw [(primary_associated _).dvd_iff_dvd_right]; exact dvd_mul_right _ _⟩
        have hcof : primary (z / s.1) = s.2.2 := by
          have h1 := primary_mul_cofactor hmd_div
          rw [primary_eq_self hzp] at h1
          exact primary_unique (mem_gDivisors.1 (cofactor_mem_gDivisors hmd_div)).2.1 hkp
            (assoc_cancel_left hm0 (associated_iff_primary_eq.2 h1))
        let u0 := s.2.1 * (primaryUnit_isUnit (s.1 * s.2.2)).unit⁻¹.val
        have hu0_unit : IsUnit u0 := hu_unit.mul (primaryUnit_isUnit (s.1 * s.2.2)).unit⁻¹.isUnit
        have huz : u0 * z = s.2.1 * s.1 * s.2.2 := by
          dsimp only [u0, z, primary]
          have hinv := primaryUnit_inv_mul (s.1 * s.2.2)
          calc s.2.1 * (primaryUnit_isUnit (s.1 * s.2.2)).unit⁻¹.val *
                (primaryUnit (s.1 * s.2.2) * (s.1 * s.2.2))
              = s.2.1 * ((primaryUnit_isUnit (s.1 * s.2.2)).unit⁻¹.val *
                  primaryUnit (s.1 * s.2.2)) * (s.1 * s.2.2) := by ring
            _ = s.2.1 * 1 * (s.1 * s.2.2) := by rw [hinv]
            _ = s.2.1 * s.1 * s.2.2 := by ring
        refine ⟨⟨(u0, z), s.1⟩, Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_product.2
          ⟨(mem_gUnits_iff u0).2 hu0_unit, Finset.mem_filter.2 ⟨mem_gPrimaryBall.2 ⟨hzp, hzX⟩, trivial⟩⟩,
          by rw [huz]; exact hdvd⟩, Finset.mem_filter.2 ⟨hmd_div, hmU⟩⟩, ?_⟩
        rcases s with ⟨m, ⟨u, k⟩⟩
        simp only [Sigma.mk.inj_iff, true_and, heq_eq_eq]
        refine Prod.ext ?_ hcof
        rw [hcof]
        dsimp only [u0]
        rw [mul_assoc, primaryUnit_inv_mul_unit (m * k), mul_one]
      · intro _ _; rfl
    have hR : ∑ z ∈ (gPrimaryBall X).filter (fun z => IsCoprime z d),
        ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U),
          (gMu m : ℝ) * Real.log (gnorm (primary (z / m)) : ℝ) =
        ∑ m ∈ (gPrimaryBall U).filter (fun m => IsCoprime m d),
          (gMu m : ℝ) * ∑ k ∈ (gPrimaryBall (X / gnorm m)).filter (fun k => IsCoprime k d),
            Real.log (gnorm k : ℝ) := by
      have h1 : ∑ z ∈ (gPrimaryBall X).filter (fun z => IsCoprime z d),
          ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U),
            (gMu m : ℝ) * Real.log (gnorm (primary (z / m)) : ℝ) =
          ∑ t ∈ ((gPrimaryBall X).filter (fun z => IsCoprime z d)).sigma
            (fun z => (gDivisors z).filter (fun m => gnorm m ≤ U)),
            (gMu t.2 : ℝ) * Real.log (gnorm (primary (t.1 / t.2)) : ℝ) := by rw [Finset.sum_sigma]
      have h2 : ∑ m ∈ (gPrimaryBall U).filter (fun m => IsCoprime m d),
          (gMu m : ℝ) * ∑ k ∈ (gPrimaryBall (X / gnorm m)).filter (fun k => IsCoprime k d),
            Real.log (gnorm k : ℝ) =
          ∑ s ∈ ((gPrimaryBall U).filter (fun m => IsCoprime m d)).sigma
            (fun m => (gPrimaryBall (X / gnorm m)).filter (fun k => IsCoprime k d)),
            (gMu s.1 : ℝ) * Real.log (gnorm s.2 : ℝ) := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun m _ => by rw [Finset.mul_sum]
      rw [h1, h2]
      refine Finset.sum_bij (fun t _ => ⟨t.2, primary (t.1 / t.2)⟩) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro t ht
        rcases Finset.mem_sigma.1 ht with ⟨hzf, hmf⟩
        rcases Finset.mem_filter.1 hzf with ⟨hzb, hzc⟩
        rcases Finset.mem_filter.1 hmf with ⟨hmd_div, hmU⟩
        have hmp := (mem_gDivisors.1 hmd_div).2.1
        have hm0 := isPrimary_ne_zero hmp
        have hmd_cop : IsCoprime t.2 d := isCoprime_of_dvd_left (mem_gDivisors.1 hmd_div).2.2 hzc
        have hkd_cop : IsCoprime (primary (t.1 / t.2)) d :=
          isCoprime_of_dvd_left (mem_gDivisors.1 (cofactor_mem_gDivisors hmd_div)).2.2 hzc
        have hk_norm : gnorm (primary (t.1 / t.2)) ≤ X / gnorm t.2 := by
          rw [Nat.le_div_iff_mul_le ((gnorm_pos_iff t.2).2 hm0), mul_comm, ← gnorm_eq_mul_cofactor hmd_div]
          exact (mem_gPrimaryBall.1 hzb).2
        exact Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨mem_gPrimaryBall.2 ⟨hmp, hmU⟩, hmd_cop⟩,
          Finset.mem_filter.2 ⟨mem_gPrimaryBall.2
            ⟨(mem_gDivisors.1 (cofactor_mem_gDivisors hmd_div)).2.1, hk_norm⟩, hkd_cop⟩⟩
      · intro t1 ht1 t2 ht2 heq
        have hm_eq : t1.2 = t2.2 := by simpa using congrArg Sigma.fst heq
        have hk_eq : primary (t1.1 / t1.2) = primary (t2.1 / t2.2) := by
          have := (Sigma.mk.inj_iff.1 heq).2
          simpa [hm_eq] using this
        rcases Finset.mem_sigma.1 ht1 with ⟨hz1, hm1⟩
        rcases Finset.mem_sigma.1 ht2 with ⟨hz2, hm2⟩
        have hz1p := (mem_gPrimaryBall.1 (Finset.mem_filter.1 hz1).1).1
        have hz2p := (mem_gPrimaryBall.1 (Finset.mem_filter.1 hz2).1).1
        have hz_eq : t1.1 = t2.1 := by
          have h1 := primary_mul_cofactor (Finset.mem_filter.1 hm1).1
          have h2 := primary_mul_cofactor (Finset.mem_filter.1 hm2).1
          rw [primary_eq_self hz1p] at h1; rw [primary_eq_self hz2p] at h2
          rw [← h1, ← h2, hk_eq, hm_eq]
        cases t1; cases t2; simp only at hm_eq hz_eq; subst hm_eq; subst hz_eq; rfl
      · intro s hs
        rcases Finset.mem_sigma.1 hs with ⟨hmf, hkf⟩
        rcases Finset.mem_filter.1 hmf with ⟨hmb, hmc⟩
        rcases Finset.mem_filter.1 hkf with ⟨hkb, hkc⟩
        rcases mem_gPrimaryBall.1 hmb with ⟨hmp, hmU⟩
        rcases mem_gPrimaryBall.1 hkb with ⟨hkp, hk_norm⟩
        have hm0 := isPrimary_ne_zero hmp
        have hk0 := isPrimary_ne_zero hkp
        let z := primary (s.1 * s.2)
        have hzp : IsPrimary z := isPrimary_primary (mul_ne_zero hm0 hk0)
        have hz0 : z ≠ 0 := isPrimary_ne_zero hzp
        have hzX : gnorm z ≤ X := by
          rw [gnorm_primary, gnorm_mul, mul_comm]
          exact (Nat.le_div_iff_mul_le ((gnorm_pos_iff s.1).2 hm0)).1 hk_norm
        have hzc : IsCoprime z d := by
          dsimp only [z, primary]
          exact (isCoprime_unit_mul_left_iff (primaryUnit_isUnit _)).2 (hmc.mul_left hkc)
        have hmd_div : s.1 ∈ gDivisors z :=
          mem_gDivisors.2 ⟨hz0, hmp, by rw [(primary_associated _).dvd_iff_dvd_right]; exact dvd_mul_right _ _⟩
        have hcof : primary (z / s.1) = s.2 := by
          have h1 := primary_mul_cofactor hmd_div
          rw [primary_eq_self hzp] at h1
          exact primary_unique (mem_gDivisors.1 (cofactor_mem_gDivisors hmd_div)).2.1 hkp
            (assoc_cancel_left hm0 (associated_iff_primary_eq.2 h1))
        refine ⟨⟨z, s.1⟩, Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨mem_gPrimaryBall.2 ⟨hzp, hzX⟩, hzc⟩,
          Finset.mem_filter.2 ⟨hmd_div, hmU⟩⟩, ?_⟩
        cases s; simp only [Sigma.mk.inj_iff, true_and, heq_eq_eq]; exact hcof
    rw [hL, hR, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc |∑ m ∈ (gPrimaryBall U).filter (fun m => IsCoprime m d),
          ((gMu m : ℝ) * ∑ p ∈ (gUnits ×ˢ gPrimaryBall (X / gnorm m)).filter
              (fun p => d ∣ a - p.1 * m * p.2), Real.log (gnorm p.2 : ℝ) -
            (4 / (gPhi d : ℝ)) * ((gMu m : ℝ) * ∑ k ∈ (gPrimaryBall (X / gnorm m)).filter
              (fun k => IsCoprime k d), Real.log (gnorm k : ℝ)))|
        ≤ ∑ m ∈ (gPrimaryBall U).filter (fun m => IsCoprime m d),
            |(gMu m : ℝ) * ((∑ p ∈ (gUnits ×ˢ gPrimaryBall (X / gnorm m)).filter
              (fun p => d ∣ a - p.1 * m * p.2), Real.log (gnorm p.2 : ℝ)) -
              (4 / (gPhi d : ℝ)) * ∑ k ∈ (gPrimaryBall (X / gnorm m)).filter
                (fun k => IsCoprime k d), Real.log (gnorm k : ℝ))| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          refine Finset.sum_congr rfl fun m _ => by congr 1; ring
      _ ≤ ∑ m ∈ (gPrimaryBall U).filter (fun m => IsCoprime m d),
            (2 * Real.log ((X : ℝ) + 1) + 3) *
              ((10 * Real.sqrt (((X / gnorm m : ℕ) : ℝ) / (gnorm d : ℝ)) + 30) +
                ((gTau d : ℝ) / (gPhi d : ℝ)) * (10 * Real.sqrt ((X / gnorm m : ℕ) : ℝ) + 30)) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hmc := (Finset.mem_filter.1 hm).2
          have hmu_le : |(gMu m : ℝ)| ≤ 1 := by unfold gMu; split_ifs <;> simp
          have hb := cong_sub_main_log_bound (X / gnorm m) hdp hmc (a := a)
          have hlog_le : Real.log (((X / gnorm m : ℕ) : ℝ) + 1) ≤ Real.log ((X : ℝ) + 1) := by
            refine Real.log_le_log (by positivity) ?_
            have : X / gnorm m ≤ X := Nat.div_le_self X _
            have : ((X / gnorm m : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast this
            linarith only [this]
          rw [abs_mul]
          calc |(gMu m : ℝ)| * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hmu_le (abs_nonneg _)
            _ = _ := one_mul _
            _ ≤ (2 * Real.log (((X / gnorm m : ℕ) : ℝ) + 1) + 3) * _ := hb
            _ ≤ (2 * Real.log ((X : ℝ) + 1) + 3) * _ :=
                mul_le_mul_of_nonneg_right (by linarith only [hlog_le]) (by positivity)
      _ ≤ ∑ m ∈ gPrimaryBall U,
            (2 * Real.log ((X : ℝ) + 1) + 3) *
              ((10 * Real.sqrt (((X / gnorm m : ℕ) : ℝ) / (gnorm d : ℝ)) + 30) +
                ((gTau d : ℝ) / (gPhi d : ℝ)) * (10 * Real.sqrt ((X / gnorm m : ℕ) : ℝ) + 30)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ = (2 * Real.log ((X : ℝ) + 1) + 3) * ∑ m ∈ gPrimaryBall U, _ := (Finset.mul_sum _ _ _).symm
  -- Sum over d ∈ (gPrimaryBall Q).filter (IsCoprime a)
  have hsqrt_m : ∀ m ∈ gPrimaryBall U,
      Real.sqrt ((X / gnorm m : ℕ) : ℝ) ≤ Real.sqrt (X : ℝ) / Real.sqrt (gnorm m : ℝ) := by
    intro m hm
    have hm0 : m ≠ 0 := isPrimary_ne_zero (mem_gPrimaryBall.1 hm).1
    have hgn_pos : (0 : ℝ) < (gnorm m : ℝ) := by exact_mod_cast (gnorm_pos_iff m).2 hm0
    rw [← Real.sqrt_div (Nat.cast_nonneg X)]
    refine Real.sqrt_le_sqrt ?_
    rw [le_div_iff₀ hgn_pos]
    exact_mod_cast Nat.div_mul_le_self X (gnorm m)
  have hsum_m_inv : ∑ m ∈ gPrimaryBall U, (1 : ℝ) / Real.sqrt (gnorm m : ℝ) ≤ 80 * Real.sqrt (U : ℝ) :=
    sum_inv_sqrt_gnorm_le hU
  have hsum_d_inv : ∑ d ∈ gPrimaryBall Q, (1 : ℝ) / Real.sqrt (gnorm d : ℝ) ≤ 80 * Real.sqrt (Q : ℝ) :=
    sum_inv_sqrt_gnorm_le hQ
  have hcard_U : ((gPrimaryBall U).card : ℝ) ≤ 20 * (U : ℝ) := card_gPrimaryBall_le_twenty hU
  have hcard_Q : ((gPrimaryBall Q).card : ℝ) ≤ 20 * (Q : ℝ) := card_gPrimaryBall_le_twenty hQ
  have htau_phi : ∑ d ∈ gPrimaryBall Q, (gTau d : ℝ) / (gPhi d : ℝ) ≤
      (20 * (Real.log (Q : ℝ) + 1)) ^ 4 := by
    calc ∑ d ∈ gPrimaryBall Q, (gTau d : ℝ) / (gPhi d : ℝ)
        ≤ ∑ d ∈ gPrimaryBall Q, ((gTau d : ℝ) ^ 2) / (gnorm d : ℝ) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd0 : d ≠ 0 := isPrimary_ne_zero (mem_gPrimaryBall.1 hd).1
          have hgn_pos : (0 : ℝ) < (gnorm d : ℝ) := by exact_mod_cast (gnorm_pos_iff d).2 hd0
          have h := gnorm_div_gPhi_le_gTau hd0
          have heq : (gTau d : ℝ) / (gPhi d : ℝ) =
              ((gTau d : ℝ) * ((gnorm d : ℝ) / (gPhi d : ℝ))) / (gnorm d : ℝ) := by
            field_simp [hgn_pos.ne']
          rw [heq, sq]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) hgn_pos.le
      _ ≤ (20 * (Real.log (Q : ℝ) + 1)) ^ 4 := sum_gTau_sq_div_gnorm_le hQ
  have hsum_m_sqrt : ∑ m ∈ gPrimaryBall U, Real.sqrt ((X / gnorm m : ℕ) : ℝ) ≤
      80 * Real.sqrt (X : ℝ) * Real.sqrt (U : ℝ) := by
    calc ∑ m ∈ gPrimaryBall U, Real.sqrt ((X / gnorm m : ℕ) : ℝ)
        ≤ ∑ m ∈ gPrimaryBall U, Real.sqrt (X : ℝ) * ((1 : ℝ) / Real.sqrt (gnorm m : ℝ)) :=
          Finset.sum_le_sum fun m hm => by simpa [div_eq_mul_inv] using hsqrt_m m hm
      _ = Real.sqrt (X : ℝ) * ∑ m ∈ gPrimaryBall U, (1 : ℝ) / Real.sqrt (gnorm m : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ Real.sqrt (X : ℝ) * (80 * Real.sqrt (U : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_m_inv (Real.sqrt_nonneg _)
      _ = 80 * Real.sqrt (X : ℝ) * Real.sqrt (U : ℝ) := by ring
  calc ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d), _
      ≤ ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
          (2 * Real.log ((X : ℝ) + 1) + 3) * ∑ m ∈ gPrimaryBall U,
            ((10 * Real.sqrt (((X / gnorm m : ℕ) : ℝ) / (gnorm d : ℝ)) + 30) +
              ((gTau d : ℝ) / (gPhi d : ℝ)) * (10 * Real.sqrt ((X / gnorm m : ℕ) : ℝ) + 30)) :=
        Finset.sum_le_sum hper_d
    _ ≤ ∑ d ∈ gPrimaryBall Q,
          (2 * Real.log ((X : ℝ) + 1) + 3) * ∑ m ∈ gPrimaryBall U,
            ((10 * Real.sqrt (((X / gnorm m : ℕ) : ℝ) / (gnorm d : ℝ)) + 30) +
              ((gTau d : ℝ) / (gPhi d : ℝ)) * (10 * Real.sqrt ((X / gnorm m : ℕ) : ℝ) + 30)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
    _ = (2 * Real.log ((X : ℝ) + 1) + 3) *
        (10 * (∑ d ∈ gPrimaryBall Q, (1 : ℝ) / Real.sqrt (gnorm d : ℝ)) *
            (∑ m ∈ gPrimaryBall U, Real.sqrt ((X / gnorm m : ℕ) : ℝ)) +
          30 * ((gPrimaryBall Q).card : ℝ) * ((gPrimaryBall U).card : ℝ) +
          (∑ d ∈ gPrimaryBall Q, (gTau d : ℝ) / (gPhi d : ℝ)) *
            (10 * (∑ m ∈ gPrimaryBall U, Real.sqrt ((X / gnorm m : ℕ) : ℝ)) +
              30 * ((gPrimaryBall U).card : ℝ))) := by
        rw [← Finset.mul_sum]
        congr 1
        have hrew : ∀ d ∈ gPrimaryBall Q,
            ∑ m ∈ gPrimaryBall U,
              ((10 * Real.sqrt (((X / gnorm m : ℕ) : ℝ) / (gnorm d : ℝ)) + 30) +
                ((gTau d : ℝ) / (gPhi d : ℝ)) * (10 * Real.sqrt ((X / gnorm m : ℕ) : ℝ) + 30)) =
            10 * ((1 : ℝ) / Real.sqrt (gnorm d : ℝ)) *
              (∑ m ∈ gPrimaryBall U, Real.sqrt ((X / gnorm m : ℕ) : ℝ)) +
            30 * ((gPrimaryBall U).card : ℝ) +
            ((gTau d : ℝ) / (gPhi d : ℝ)) *
              (10 * (∑ m ∈ gPrimaryBall U, Real.sqrt ((X / gnorm m : ℕ) : ℝ)) +
                30 * ((gPrimaryBall U).card : ℝ)) := by
          intro d _
          have h1 : ∀ m ∈ gPrimaryBall U,
              Real.sqrt (((X / gnorm m : ℕ) : ℝ) / (gnorm d : ℝ)) =
                ((1 : ℝ) / Real.sqrt (gnorm d : ℝ)) * Real.sqrt ((X / gnorm m : ℕ) : ℝ) := by
            intro m _; rw [Real.sqrt_div (Nat.cast_nonneg _)]; ring
          simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
          have h2 : ∑ m ∈ gPrimaryBall U, Real.sqrt (((X / gnorm m : ℕ) : ℝ) / (gnorm d : ℝ)) =
              ((1 : ℝ) / Real.sqrt (gnorm d : ℝ)) *
                ∑ m ∈ gPrimaryBall U, Real.sqrt ((X / gnorm m : ℕ) : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m hm => h1 m hm
          rw [h2]; ring
        rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_add_distrib]
        simp only [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ (2 * Real.log ((X : ℝ) + 1) + 3) *
        (64000 * Real.sqrt (X : ℝ) * Real.sqrt (Q : ℝ) * Real.sqrt (U : ℝ) +
          12000 * (Q : ℝ) * (U : ℝ) +
          (800 * Real.sqrt (X : ℝ) * Real.sqrt (U : ℝ) + 600 * (U : ℝ)) *
            (20 * (Real.log (Q : ℝ) + 1)) ^ 4) := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith only [hlogX_nn])
        have ht1 : 10 * (∑ d ∈ gPrimaryBall Q, (1 : ℝ) / Real.sqrt (gnorm d : ℝ)) *
            (∑ m ∈ gPrimaryBall U, Real.sqrt ((X / gnorm m : ℕ) : ℝ)) ≤
            64000 * Real.sqrt (X : ℝ) * Real.sqrt (Q : ℝ) * Real.sqrt (U : ℝ) := by
          have hnn1 : 0 ≤ ∑ d ∈ gPrimaryBall Q, (1 : ℝ) / Real.sqrt (gnorm d : ℝ) :=
            Finset.sum_nonneg fun _ _ => by positivity
          have hnn2 : 0 ≤ ∑ m ∈ gPrimaryBall U, Real.sqrt ((X / gnorm m : ℕ) : ℝ) :=
            Finset.sum_nonneg fun _ _ => by positivity
          calc 10 * (∑ d ∈ gPrimaryBall Q, (1 : ℝ) / Real.sqrt (gnorm d : ℝ)) *
                (∑ m ∈ gPrimaryBall U, Real.sqrt ((X / gnorm m : ℕ) : ℝ))
              ≤ 10 * (80 * Real.sqrt (Q : ℝ)) * (80 * Real.sqrt (X : ℝ) * Real.sqrt (U : ℝ)) := by
                have hmul := mul_le_mul hsum_d_inv hsum_m_sqrt hnn2 (by positivity)
                linarith only [hmul]
            _ = 64000 * Real.sqrt (X : ℝ) * Real.sqrt (Q : ℝ) * Real.sqrt (U : ℝ) := by ring
        have ht2 : 30 * ((gPrimaryBall Q).card : ℝ) * ((gPrimaryBall U).card : ℝ) ≤
            12000 * (Q : ℝ) * (U : ℝ) := by
          have hmul := mul_le_mul hcard_Q hcard_U (Nat.cast_nonneg _) (by positivity)
          linarith only [hmul]
        have ht3 : (∑ d ∈ gPrimaryBall Q, (gTau d : ℝ) / (gPhi d : ℝ)) *
            (10 * (∑ m ∈ gPrimaryBall U, Real.sqrt ((X / gnorm m : ℕ) : ℝ)) +
              30 * ((gPrimaryBall U).card : ℝ)) ≤
            (800 * Real.sqrt (X : ℝ) * Real.sqrt (U : ℝ) + 600 * (U : ℝ)) *
              (20 * (Real.log (Q : ℝ) + 1)) ^ 4 := by
          have hnn : 0 ≤ 10 * (∑ m ∈ gPrimaryBall U, Real.sqrt ((X / gnorm m : ℕ) : ℝ)) +
              30 * ((gPrimaryBall U).card : ℝ) := by
            have hsm : 0 ≤ ∑ m ∈ gPrimaryBall U, Real.sqrt ((X / gnorm m : ℕ) : ℝ) :=
              Finset.sum_nonneg fun _ _ => by positivity
            positivity
          have h2 : 10 * (∑ m ∈ gPrimaryBall U, Real.sqrt ((X / gnorm m : ℕ) : ℝ)) +
              30 * ((gPrimaryBall U).card : ℝ) ≤
              800 * Real.sqrt (X : ℝ) * Real.sqrt (U : ℝ) + 600 * (U : ℝ) := by
            linarith only [hsum_m_sqrt, hcard_U]
          calc (∑ d ∈ gPrimaryBall Q, (gTau d : ℝ) / (gPhi d : ℝ)) *
                (10 * (∑ m ∈ gPrimaryBall U, Real.sqrt ((X / gnorm m : ℕ) : ℝ)) +
                  30 * ((gPrimaryBall U).card : ℝ))
              ≤ (20 * (Real.log (Q : ℝ) + 1)) ^ 4 *
                  (800 * Real.sqrt (X : ℝ) * Real.sqrt (U : ℝ) + 600 * (U : ℝ)) :=
                mul_le_mul htau_phi h2 hnn (by positivity)
            _ = (800 * Real.sqrt (X : ℝ) * Real.sqrt (U : ℝ) + 600 * (U : ℝ)) *
                  (20 * (Real.log (Q : ℝ) + 1)) ^ 4 := mul_comm _ _
        linarith only [ht1, ht2, ht3]

/-- Type I_2 congruence error summed over `d ∈ (gPrimaryBall Q).filter (IsCoprime a)`. -/
lemma typeI_S2_bv_error {X Q U V : ℕ} (hX : 2 ≤ X) (hQ : 1 ≤ Q) (hU : 1 ≤ U) (hV : 1 ≤ V)
    (hUVX : U * V ≤ X) (a : GaussianInt) :
    ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
      |(∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall X).filter (fun z => d ∣ a - u * z),
          ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U * V), vaughanC U V m) -
        (4 / (gPhi d : ℝ)) * ∑ z ∈ (gPrimaryBall X).filter (fun z => IsCoprime z d),
          ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U * V), vaughanC U V m| ≤
      Real.log (X : ℝ) *
        (64000 * Real.sqrt (X : ℝ) * Real.sqrt (Q : ℝ) * Real.sqrt ((U * V : ℕ) : ℝ) +
          12000 * (Q : ℝ) * ((U * V : ℕ) : ℝ) +
          (800 * Real.sqrt (X : ℝ) * Real.sqrt ((U * V : ℕ) : ℝ) + 600 * ((U * V : ℕ) : ℝ)) *
            (20 * (Real.log (Q : ℝ) + 1)) ^ 4) := by
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have hUV1 : 1 ≤ U * V := Nat.mul_pos hU hV
  have hper_d : ∀ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
      |(∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall X).filter (fun z => d ∣ a - u * z),
          ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U * V), vaughanC U V m) -
        (4 / (gPhi d : ℝ)) * ∑ z ∈ (gPrimaryBall X).filter (fun z => IsCoprime z d),
          ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U * V), vaughanC U V m| ≤
      Real.log (X : ℝ) *
        ∑ m ∈ gPrimaryBall (U * V),
          ((10 * Real.sqrt (((X / gnorm m : ℕ) : ℝ) / (gnorm d : ℝ)) + 30) +
            ((gTau d : ℝ) / (gPhi d : ℝ)) * (10 * Real.sqrt ((X / gnorm m : ℕ) : ℝ) + 30)) := by
    intro d hd_mem
    rcases Finset.mem_filter.1 hd_mem with ⟨hdb, had⟩
    have hdp : IsPrimary d := (mem_gPrimaryBall.1 hdb).1
    have hL : ∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall X).filter (fun z => d ∣ a - u * z),
        ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U * V), vaughanC U V m =
        ∑ m ∈ (gPrimaryBall (U * V)).filter (fun m => IsCoprime m d),
          vaughanC U V m *
            (((gUnits ×ˢ gPrimaryBall (X / gnorm m)).filter
              (fun p => d ∣ a - p.1 * m * p.2)).card : ℝ) := by
      have h1 : ∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall X).filter (fun z => d ∣ a - u * z),
          ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U * V), vaughanC U V m =
          ∑ t ∈ ((gUnits ×ˢ (gPrimaryBall X).filter (fun _ => True)).filter
            (fun p => d ∣ a - p.1 * p.2)).sigma (fun p => (gDivisors p.2).filter (fun m => gnorm m ≤ U * V)),
            vaughanC U V t.2 := by
        rw [Finset.sum_sigma, Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun u _ => by simp only [Finset.filter_true, ← Finset.sum_filter]
      have h2 : ∑ m ∈ (gPrimaryBall (U * V)).filter (fun m => IsCoprime m d),
          vaughanC U V m *
            (((gUnits ×ˢ gPrimaryBall (X / gnorm m)).filter
              (fun p => d ∣ a - p.1 * m * p.2)).card : ℝ) =
          ∑ s ∈ ((gPrimaryBall (U * V)).filter (fun m => IsCoprime m d)).sigma
            (fun m => (gUnits ×ˢ gPrimaryBall (X / gnorm m)).filter (fun p => d ∣ a - p.1 * m * p.2)),
            vaughanC U V s.1 := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun m _ => by simp only [Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [h1, h2]
      refine Finset.sum_bij
        (fun t _ => ⟨t.2, (t.1.1 * (primaryUnit_isUnit (t.2 * primary (t.1.2 / t.2))).unit.val, primary (t.1.2 / t.2))⟩)
        ?_ ?_ ?_ (fun _ _ => rfl)
      · intro t ht
        rcases Finset.mem_sigma.1 ht with ⟨hp, hm⟩
        rcases Finset.mem_filter.1 hp with ⟨hprod, hdvd⟩
        rcases Finset.mem_product.1 hprod with ⟨hu, hz⟩
        have hzb := (Finset.mem_filter.1 hz).1
        rcases Finset.mem_filter.1 hm with ⟨hmd_div, hmUV⟩
        have hmp := (mem_gDivisors.1 hmd_div).2.1
        have hm0 := isPrimary_ne_zero hmp
        have hzp := (mem_gPrimaryBall.1 hzb).1
        have hzX := (mem_gPrimaryBall.1 hzb).2
        have hu_unit := (mem_gUnits_iff t.1.1).1 hu
        let k := primary (t.1.2 / t.2)
        have hkp := (mem_gDivisors.1 (cofactor_mem_gDivisors hmd_div)).2.1
        have hmk : primary (t.2 * k) = t.1.2 := by
          rw [primary_mul_cofactor hmd_div, primary_eq_self hzp]
        have hmk_eq : (primaryUnit_isUnit (t.2 * k)).unit.val * (t.2 * k) = t.1.2 := by
          simpa [primary] using hmk
        have hu'_unit : IsUnit (t.1.1 * (primaryUnit_isUnit (t.2 * k)).unit.val) :=
          hu_unit.mul (primaryUnit_isUnit (t.2 * k)).unit.isUnit
        have hprod_eq : (t.1.1 * (primaryUnit_isUnit (t.2 * k)).unit.val) * t.2 * k = t.1.1 * t.1.2 := by
          rw [← hmk_eq]; ring
        have hmd_cop : IsCoprime t.2 d := by
          rcases hdvd with ⟨q, hq⟩
          have ha_eq : a = t.1.1 * t.1.2 + d * q := by linear_combination hq
          rw [ha_eq] at had
          have hcop := (IsCoprime.add_mul_left_left_iff (y := d) (z := q)).1 (by simpa [mul_comm] using had)
          exact isCoprime_of_dvd_left (mem_gDivisors.1 hmd_div).2.2 hcop.of_mul_left_right
        have hk_norm : gnorm k ≤ X / gnorm t.2 := by
          rw [Nat.le_div_iff_mul_le ((gnorm_pos_iff t.2).2 hm0), mul_comm, ← gnorm_eq_mul_cofactor hmd_div]
          exact hzX
        exact Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨mem_gPrimaryBall.2 ⟨hmp, hmUV⟩, hmd_cop⟩,
          Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨(mem_gUnits_iff _).2 hu'_unit,
            mem_gPrimaryBall.2 ⟨hkp, hk_norm⟩⟩, by rw [hprod_eq]; exact hdvd⟩⟩
      · intro t1 ht1 t2 ht2 heq
        have hm_eq : t1.2 = t2.2 := by simpa using congrArg Sigma.fst heq
        have hsnd : (t1.1.1 * (primaryUnit_isUnit (t1.2 * primary (t1.1.2 / t1.2))).unit.val,
            primary (t1.1.2 / t1.2)) =
            (t2.1.1 * (primaryUnit_isUnit (t2.2 * primary (t2.1.2 / t2.2))).unit.val,
            primary (t2.1.2 / t2.2)) := by
          have := (Sigma.mk.inj_iff.1 heq).2; simpa [hm_eq] using this
        have hk_eq : primary (t1.1.2 / t1.2) = primary (t2.1.2 / t2.2) := congrArg Prod.snd hsnd
        have hu_eq : t1.1.1 * (primaryUnit_isUnit (t1.2 * primary (t1.1.2 / t1.2))).unit.val =
            t2.1.1 * (primaryUnit_isUnit (t2.2 * primary (t2.1.2 / t2.2))).unit.val := congrArg Prod.fst hsnd
        rcases Finset.mem_sigma.1 ht1 with ⟨hp1, hm1⟩
        rcases Finset.mem_sigma.1 ht2 with ⟨hp2, hm2⟩
        have hz1p := (mem_gPrimaryBall.1 (Finset.mem_filter.1 (Finset.mem_product.1 (Finset.mem_filter.1 hp1).1).2).1).1
        have hz2p := (mem_gPrimaryBall.1 (Finset.mem_filter.1 (Finset.mem_product.1 (Finset.mem_filter.1 hp2).1).2).1).1
        have hz_eq : t1.1.2 = t2.1.2 := by
          have h1 := primary_mul_cofactor (Finset.mem_filter.1 hm1).1
          have h2 := primary_mul_cofactor (Finset.mem_filter.1 hm2).1
          rw [primary_eq_self hz1p] at h1; rw [primary_eq_self hz2p] at h2
          rw [← h1, ← h2, hk_eq, hm_eq]
        have hu1_eq : t1.1.1 = t2.1.1 := by
          rw [hk_eq, hm_eq] at hu_eq
          exact mul_right_cancel₀ (primaryUnit_isUnit _).unit.ne_zero hu_eq
        rcases t1 with ⟨⟨u1, z1⟩, m1⟩
        rcases t2 with ⟨⟨u2, z2⟩, m2⟩
        simp only at hm_eq hz_eq hu1_eq; subst hm_eq; subst hz_eq; subst hu1_eq; rfl
      · intro s hs
        rcases Finset.mem_sigma.1 hs with ⟨hmf, hpf⟩
        rcases Finset.mem_filter.1 hmf with ⟨hmb, _⟩
        rcases mem_gPrimaryBall.1 hmb with ⟨hmp, hmUV⟩
        rcases Finset.mem_filter.1 hpf with ⟨hpr, hdvd⟩
        rcases Finset.mem_product.1 hpr with ⟨hu, hk⟩
        rcases mem_gPrimaryBall.1 hk with ⟨hkp, hk_norm⟩
        have hu_unit := (mem_gUnits_iff s.2.1).1 hu
        have hm0 := isPrimary_ne_zero hmp
        have hk0 := isPrimary_ne_zero hkp
        let z := primary (s.1 * s.2.2)
        have hzp : IsPrimary z := isPrimary_primary (mul_ne_zero hm0 hk0)
        have hz0 : z ≠ 0 := isPrimary_ne_zero hzp
        have hzX : gnorm z ≤ X := by
          rw [gnorm_primary, gnorm_mul, mul_comm]
          exact (Nat.le_div_iff_mul_le ((gnorm_pos_iff s.1).2 hm0)).1 hk_norm
        have hmd_div : s.1 ∈ gDivisors z :=
          mem_gDivisors.2 ⟨hz0, hmp, by rw [(primary_associated _).dvd_iff_dvd_right]; exact dvd_mul_right _ _⟩
        have hcof : primary (z / s.1) = s.2.2 := by
          have h1 := primary_mul_cofactor hmd_div
          rw [primary_eq_self hzp] at h1
          exact primary_unique (mem_gDivisors.1 (cofactor_mem_gDivisors hmd_div)).2.1 hkp
            (assoc_cancel_left hm0 (associated_iff_primary_eq.2 h1))
        let u0 := s.2.1 * (primaryUnit_isUnit (s.1 * s.2.2)).unit⁻¹.val
        have hu0_unit : IsUnit u0 := hu_unit.mul (primaryUnit_isUnit (s.1 * s.2.2)).unit⁻¹.isUnit
        have huz : u0 * z = s.2.1 * s.1 * s.2.2 := by
          dsimp only [u0, z, primary]
          have hinv := primaryUnit_inv_mul (s.1 * s.2.2)
          calc s.2.1 * (primaryUnit_isUnit (s.1 * s.2.2)).unit⁻¹.val *
                (primaryUnit (s.1 * s.2.2) * (s.1 * s.2.2))
              = s.2.1 * ((primaryUnit_isUnit (s.1 * s.2.2)).unit⁻¹.val *
                  primaryUnit (s.1 * s.2.2)) * (s.1 * s.2.2) := by ring
            _ = s.2.1 * 1 * (s.1 * s.2.2) := by rw [hinv]
            _ = s.2.1 * s.1 * s.2.2 := by ring
        refine ⟨⟨(u0, z), s.1⟩, Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_product.2
          ⟨(mem_gUnits_iff u0).2 hu0_unit, Finset.mem_filter.2 ⟨mem_gPrimaryBall.2 ⟨hzp, hzX⟩, trivial⟩⟩,
          by rw [huz]; exact hdvd⟩, Finset.mem_filter.2 ⟨hmd_div, hmUV⟩⟩, ?_⟩
        rcases s with ⟨m, ⟨u, k⟩⟩
        simp only [Sigma.mk.inj_iff, true_and, heq_eq_eq]
        refine Prod.ext ?_ hcof
        rw [hcof]
        dsimp only [u0]
        rw [mul_assoc, primaryUnit_inv_mul_unit (m * k), mul_one]
    have hR : ∑ z ∈ (gPrimaryBall X).filter (fun z => IsCoprime z d),
        ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U * V), vaughanC U V m =
        ∑ m ∈ (gPrimaryBall (U * V)).filter (fun m => IsCoprime m d),
          vaughanC U V m * (((gPrimaryBall (X / gnorm m)).filter (fun k => IsCoprime k d)).card : ℝ) := by
      have h1 : ∑ z ∈ (gPrimaryBall X).filter (fun z => IsCoprime z d),
          ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U * V), vaughanC U V m =
          ∑ t ∈ ((gPrimaryBall X).filter (fun z => IsCoprime z d)).sigma
            (fun z => (gDivisors z).filter (fun m => gnorm m ≤ U * V)), vaughanC U V t.2 := by
        rw [Finset.sum_sigma]
      have h2 : ∑ m ∈ (gPrimaryBall (U * V)).filter (fun m => IsCoprime m d),
          vaughanC U V m * (((gPrimaryBall (X / gnorm m)).filter (fun k => IsCoprime k d)).card : ℝ) =
          ∑ s ∈ ((gPrimaryBall (U * V)).filter (fun m => IsCoprime m d)).sigma
            (fun m => (gPrimaryBall (X / gnorm m)).filter (fun k => IsCoprime k d)),
            vaughanC U V s.1 := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun m _ => by simp only [Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [h1, h2]
      refine Finset.sum_bij (fun t _ => ⟨t.2, primary (t.1 / t.2)⟩) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro t ht
        rcases Finset.mem_sigma.1 ht with ⟨hzf, hmf⟩
        rcases Finset.mem_filter.1 hzf with ⟨hzb, hzc⟩
        rcases Finset.mem_filter.1 hmf with ⟨hmd_div, hmUV⟩
        have hmp := (mem_gDivisors.1 hmd_div).2.1
        have hm0 := isPrimary_ne_zero hmp
        have hk_norm : gnorm (primary (t.1 / t.2)) ≤ X / gnorm t.2 := by
          rw [Nat.le_div_iff_mul_le ((gnorm_pos_iff t.2).2 hm0), mul_comm, ← gnorm_eq_mul_cofactor hmd_div]
          exact (mem_gPrimaryBall.1 hzb).2
        exact Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨mem_gPrimaryBall.2 ⟨hmp, hmUV⟩,
            isCoprime_of_dvd_left (mem_gDivisors.1 hmd_div).2.2 hzc⟩,
          Finset.mem_filter.2 ⟨mem_gPrimaryBall.2
            ⟨(mem_gDivisors.1 (cofactor_mem_gDivisors hmd_div)).2.1, hk_norm⟩,
            isCoprime_of_dvd_left (mem_gDivisors.1 (cofactor_mem_gDivisors hmd_div)).2.2 hzc⟩⟩
      · intro t1 ht1 t2 ht2 heq
        have hm_eq : t1.2 = t2.2 := by simpa using congrArg Sigma.fst heq
        have hk_eq : primary (t1.1 / t1.2) = primary (t2.1 / t2.2) := by
          have := (Sigma.mk.inj_iff.1 heq).2; simpa [hm_eq] using this
        rcases Finset.mem_sigma.1 ht1 with ⟨hz1, hm1⟩
        rcases Finset.mem_sigma.1 ht2 with ⟨hz2, hm2⟩
        have hz1p := (mem_gPrimaryBall.1 (Finset.mem_filter.1 hz1).1).1
        have hz2p := (mem_gPrimaryBall.1 (Finset.mem_filter.1 hz2).1).1
        have hz_eq : t1.1 = t2.1 := by
          have h1 := primary_mul_cofactor (Finset.mem_filter.1 hm1).1
          have h2 := primary_mul_cofactor (Finset.mem_filter.1 hm2).1
          rw [primary_eq_self hz1p] at h1; rw [primary_eq_self hz2p] at h2
          rw [← h1, ← h2, hk_eq, hm_eq]
        cases t1; cases t2; simp only at hm_eq hz_eq; subst hm_eq; subst hz_eq; rfl
      · intro s hs
        rcases Finset.mem_sigma.1 hs with ⟨hmf, hkf⟩
        rcases Finset.mem_filter.1 hmf with ⟨hmb, hmc⟩
        rcases Finset.mem_filter.1 hkf with ⟨hkb, hkc⟩
        rcases mem_gPrimaryBall.1 hmb with ⟨hmp, hmUV⟩
        rcases mem_gPrimaryBall.1 hkb with ⟨hkp, hk_norm⟩
        have hm0 := isPrimary_ne_zero hmp
        have hk0 := isPrimary_ne_zero hkp
        let z := primary (s.1 * s.2)
        have hzp : IsPrimary z := isPrimary_primary (mul_ne_zero hm0 hk0)
        have hz0 : z ≠ 0 := isPrimary_ne_zero hzp
        have hzX : gnorm z ≤ X := by
          rw [gnorm_primary, gnorm_mul, mul_comm]
          exact (Nat.le_div_iff_mul_le ((gnorm_pos_iff s.1).2 hm0)).1 hk_norm
        have hzc : IsCoprime z d := by
          dsimp only [z, primary]
          exact (isCoprime_unit_mul_left_iff (primaryUnit_isUnit _)).2 (hmc.mul_left hkc)
        have hmd_div : s.1 ∈ gDivisors z :=
          mem_gDivisors.2 ⟨hz0, hmp, by rw [(primary_associated _).dvd_iff_dvd_right]; exact dvd_mul_right _ _⟩
        have hcof : primary (z / s.1) = s.2 := by
          have h1 := primary_mul_cofactor hmd_div
          rw [primary_eq_self hzp] at h1
          exact primary_unique (mem_gDivisors.1 (cofactor_mem_gDivisors hmd_div)).2.1 hkp
            (assoc_cancel_left hm0 (associated_iff_primary_eq.2 h1))
        refine ⟨⟨z, s.1⟩, Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨mem_gPrimaryBall.2 ⟨hzp, hzX⟩, hzc⟩,
          Finset.mem_filter.2 ⟨hmd_div, hmUV⟩⟩, ?_⟩
        cases s; simp only [Sigma.mk.inj_iff, true_and, heq_eq_eq]; exact hcof
    rw [hL, hR, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc |∑ m ∈ (gPrimaryBall (U * V)).filter (fun m => IsCoprime m d), _|
        ≤ ∑ m ∈ (gPrimaryBall (U * V)).filter (fun m => IsCoprime m d),
            |vaughanC U V m * ((((gUnits ×ˢ gPrimaryBall (X / gnorm m)).filter
                (fun p => d ∣ a - p.1 * m * p.2)).card : ℝ) -
              (4 / (gPhi d : ℝ)) * (((gPrimaryBall (X / gnorm m)).filter (fun k => IsCoprime k d)).card : ℝ))| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          refine Finset.sum_congr rfl fun m _ => by congr 1; ring
      _ ≤ ∑ m ∈ (gPrimaryBall (U * V)).filter (fun m => IsCoprime m d),
            Real.log (X : ℝ) *
              ((10 * Real.sqrt (((X / gnorm m : ℕ) : ℝ) / (gnorm d : ℝ)) + 30) +
                ((gTau d : ℝ) / (gPhi d : ℝ)) * (10 * Real.sqrt ((X / gnorm m : ℕ) : ℝ) + 30)) := by
          refine Finset.sum_le_sum fun m hm => ?_
          rcases Finset.mem_filter.1 hm with ⟨hmb, hmc⟩
          rcases mem_gPrimaryBall.1 hmb with ⟨hmp, hmUV⟩
          have hm0 := isPrimary_ne_zero hmp
          have hc_le : |vaughanC U V m| ≤ Real.log (X : ℝ) := by
            calc |vaughanC U V m| ≤ Real.log (gnorm m : ℝ) := abs_vaughanC_le U V hm0
              _ ≤ Real.log (X : ℝ) := Real.log_le_log (by exact_mod_cast (gnorm_pos_iff m).2 hm0)
                  (by exact_mod_cast (le_trans hmUV hUVX) : (gnorm m : ℝ) ≤ (X : ℝ))
          rw [abs_mul]
          exact mul_le_mul hc_le (cong_sub_main_card_bound (X / gnorm m) hdp hmc (a := a))
            (abs_nonneg _) hlogX_nn
      _ ≤ ∑ m ∈ gPrimaryBall (U * V), Real.log (X : ℝ) * _ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ = Real.log (X : ℝ) * ∑ m ∈ gPrimaryBall (U * V), _ := (Finset.mul_sum _ _ _).symm
  have hsqrt_m : ∀ m ∈ gPrimaryBall (U * V),
      Real.sqrt ((X / gnorm m : ℕ) : ℝ) ≤ Real.sqrt (X : ℝ) / Real.sqrt (gnorm m : ℝ) := by
    intro m hm
    have hm0 : m ≠ 0 := isPrimary_ne_zero (mem_gPrimaryBall.1 hm).1
    have hgn_pos : (0 : ℝ) < (gnorm m : ℝ) := by exact_mod_cast (gnorm_pos_iff m).2 hm0
    rw [← Real.sqrt_div (Nat.cast_nonneg X)]
    refine Real.sqrt_le_sqrt ?_
    rw [le_div_iff₀ hgn_pos]
    exact_mod_cast Nat.div_mul_le_self X (gnorm m)
  have hsum_m_inv := sum_inv_sqrt_gnorm_le hUV1
  have hsum_d_inv := sum_inv_sqrt_gnorm_le hQ
  have hcard_UV := card_gPrimaryBall_le_twenty hUV1
  have hcard_Q := card_gPrimaryBall_le_twenty hQ
  have htau_phi : ∑ d ∈ gPrimaryBall Q, (gTau d : ℝ) / (gPhi d : ℝ) ≤
      (20 * (Real.log (Q : ℝ) + 1)) ^ 4 := by
    calc ∑ d ∈ gPrimaryBall Q, (gTau d : ℝ) / (gPhi d : ℝ)
        ≤ ∑ d ∈ gPrimaryBall Q, ((gTau d : ℝ) ^ 2) / (gnorm d : ℝ) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd0 : d ≠ 0 := isPrimary_ne_zero (mem_gPrimaryBall.1 hd).1
          have hgn_pos : (0 : ℝ) < (gnorm d : ℝ) := by exact_mod_cast (gnorm_pos_iff d).2 hd0
          have h := gnorm_div_gPhi_le_gTau hd0
          have heq : (gTau d : ℝ) / (gPhi d : ℝ) =
              ((gTau d : ℝ) * ((gnorm d : ℝ) / (gPhi d : ℝ))) / (gnorm d : ℝ) := by
            field_simp [hgn_pos.ne']
          rw [heq, sq]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) hgn_pos.le
      _ ≤ (20 * (Real.log (Q : ℝ) + 1)) ^ 4 := sum_gTau_sq_div_gnorm_le hQ
  have hsum_m_sqrt : ∑ m ∈ gPrimaryBall (U * V), Real.sqrt ((X / gnorm m : ℕ) : ℝ) ≤
      80 * Real.sqrt (X : ℝ) * Real.sqrt ((U * V : ℕ) : ℝ) := by
    calc ∑ m ∈ gPrimaryBall (U * V), Real.sqrt ((X / gnorm m : ℕ) : ℝ)
        ≤ ∑ m ∈ gPrimaryBall (U * V), Real.sqrt (X : ℝ) * ((1 : ℝ) / Real.sqrt (gnorm m : ℝ)) :=
          Finset.sum_le_sum fun m hm => by simpa [div_eq_mul_inv] using hsqrt_m m hm
      _ = Real.sqrt (X : ℝ) * ∑ m ∈ gPrimaryBall (U * V), (1 : ℝ) / Real.sqrt (gnorm m : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ Real.sqrt (X : ℝ) * (80 * Real.sqrt ((U * V : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_m_inv (Real.sqrt_nonneg _)
      _ = 80 * Real.sqrt (X : ℝ) * Real.sqrt ((U * V : ℕ) : ℝ) := by ring
  calc ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d), _
      ≤ ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d), Real.log (X : ℝ) * _ :=
        Finset.sum_le_sum hper_d
    _ ≤ ∑ d ∈ gPrimaryBall Q, Real.log (X : ℝ) * _ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
    _ = Real.log (X : ℝ) *
        (10 * (∑ d ∈ gPrimaryBall Q, (1 : ℝ) / Real.sqrt (gnorm d : ℝ)) *
            (∑ m ∈ gPrimaryBall (U * V), Real.sqrt ((X / gnorm m : ℕ) : ℝ)) +
          30 * ((gPrimaryBall Q).card : ℝ) * ((gPrimaryBall (U * V)).card : ℝ) +
          (∑ d ∈ gPrimaryBall Q, (gTau d : ℝ) / (gPhi d : ℝ)) *
            (10 * (∑ m ∈ gPrimaryBall (U * V), Real.sqrt ((X / gnorm m : ℕ) : ℝ)) +
              30 * ((gPrimaryBall (U * V)).card : ℝ))) := by
        rw [← Finset.mul_sum]
        congr 1
        have hrew : ∀ d ∈ gPrimaryBall Q,
            ∑ m ∈ gPrimaryBall (U * V),
              ((10 * Real.sqrt (((X / gnorm m : ℕ) : ℝ) / (gnorm d : ℝ)) + 30) +
                ((gTau d : ℝ) / (gPhi d : ℝ)) * (10 * Real.sqrt ((X / gnorm m : ℕ) : ℝ) + 30)) =
            10 * ((1 : ℝ) / Real.sqrt (gnorm d : ℝ)) *
              (∑ m ∈ gPrimaryBall (U * V), Real.sqrt ((X / gnorm m : ℕ) : ℝ)) +
            30 * ((gPrimaryBall (U * V)).card : ℝ) +
            ((gTau d : ℝ) / (gPhi d : ℝ)) *
              (10 * (∑ m ∈ gPrimaryBall (U * V), Real.sqrt ((X / gnorm m : ℕ) : ℝ)) +
                30 * ((gPrimaryBall (U * V)).card : ℝ)) := by
          intro d _
          have h1 : ∀ m ∈ gPrimaryBall (U * V),
              Real.sqrt (((X / gnorm m : ℕ) : ℝ) / (gnorm d : ℝ)) =
                ((1 : ℝ) / Real.sqrt (gnorm d : ℝ)) * Real.sqrt ((X / gnorm m : ℕ) : ℝ) := by
            intro m _; rw [Real.sqrt_div (Nat.cast_nonneg _)]; ring
          simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
          have h2 : ∑ m ∈ gPrimaryBall (U * V), Real.sqrt (((X / gnorm m : ℕ) : ℝ) / (gnorm d : ℝ)) =
              ((1 : ℝ) / Real.sqrt (gnorm d : ℝ)) *
                ∑ m ∈ gPrimaryBall (U * V), Real.sqrt ((X / gnorm m : ℕ) : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m hm => h1 m hm
          rw [h2]; ring
        rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_add_distrib]
        simp only [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ Real.log (X : ℝ) *
        (64000 * Real.sqrt (X : ℝ) * Real.sqrt (Q : ℝ) * Real.sqrt ((U * V : ℕ) : ℝ) +
          12000 * (Q : ℝ) * ((U * V : ℕ) : ℝ) +
          (800 * Real.sqrt (X : ℝ) * Real.sqrt ((U * V : ℕ) : ℝ) + 600 * ((U * V : ℕ) : ℝ)) *
            (20 * (Real.log (Q : ℝ) + 1)) ^ 4) := by
        refine mul_le_mul_of_nonneg_left ?_ hlogX_nn
        have ht1 : 10 * (∑ d ∈ gPrimaryBall Q, (1 : ℝ) / Real.sqrt (gnorm d : ℝ)) *
            (∑ m ∈ gPrimaryBall (U * V), Real.sqrt ((X / gnorm m : ℕ) : ℝ)) ≤
            64000 * Real.sqrt (X : ℝ) * Real.sqrt (Q : ℝ) * Real.sqrt ((U * V : ℕ) : ℝ) := by
          have hnn2 : 0 ≤ ∑ m ∈ gPrimaryBall (U * V), Real.sqrt ((X / gnorm m : ℕ) : ℝ) :=
            Finset.sum_nonneg fun _ _ => by positivity
          have hmul := mul_le_mul hsum_d_inv hsum_m_sqrt hnn2 (by positivity)
          linarith only [hmul]
        have ht2 : 30 * ((gPrimaryBall Q).card : ℝ) * ((gPrimaryBall (U * V)).card : ℝ) ≤
            12000 * (Q : ℝ) * ((U * V : ℕ) : ℝ) := by
          have hmul := mul_le_mul hcard_Q hcard_UV (Nat.cast_nonneg _) (by positivity)
          linarith only [hmul]
        have ht3 : (∑ d ∈ gPrimaryBall Q, (gTau d : ℝ) / (gPhi d : ℝ)) *
            (10 * (∑ m ∈ gPrimaryBall (U * V), Real.sqrt ((X / gnorm m : ℕ) : ℝ)) +
              30 * ((gPrimaryBall (U * V)).card : ℝ)) ≤
            (800 * Real.sqrt (X : ℝ) * Real.sqrt ((U * V : ℕ) : ℝ) + 600 * ((U * V : ℕ) : ℝ)) *
              (20 * (Real.log (Q : ℝ) + 1)) ^ 4 := by
          have hnn : 0 ≤ 10 * (∑ m ∈ gPrimaryBall (U * V), Real.sqrt ((X / gnorm m : ℕ) : ℝ)) +
              30 * ((gPrimaryBall (U * V)).card : ℝ) := by
            have hsm : 0 ≤ ∑ m ∈ gPrimaryBall (U * V), Real.sqrt ((X / gnorm m : ℕ) : ℝ) :=
              Finset.sum_nonneg fun _ _ => by positivity
            positivity
          have h2 : 10 * (∑ m ∈ gPrimaryBall (U * V), Real.sqrt ((X / gnorm m : ℕ) : ℝ)) +
              30 * ((gPrimaryBall (U * V)).card : ℝ) ≤
              800 * Real.sqrt (X : ℝ) * Real.sqrt ((U * V : ℕ) : ℝ) + 600 * ((U * V : ℕ) : ℝ) := by
            linarith only [hsum_m_sqrt, hcard_UV]
          calc (∑ d ∈ gPrimaryBall Q, (gTau d : ℝ) / (gPhi d : ℝ)) * _
              ≤ (20 * (Real.log (Q : ℝ) + 1)) ^ 4 *
                  (800 * Real.sqrt (X : ℝ) * Real.sqrt ((U * V : ℕ) : ℝ) + 600 * ((U * V : ℕ) : ℝ)) :=
                mul_le_mul htau_phi h2 hnn (by positivity)
            _ = (800 * Real.sqrt (X : ℝ) * Real.sqrt ((U * V : ℕ) : ℝ) + 600 * ((U * V : ℕ) : ℝ)) *
                  (20 * (Real.log (Q : ℝ) + 1)) ^ 4 := mul_comm _ _
        linarith only [ht1, ht2, ht3]

/-! ### Section 3: Uniform Siegel–Walfisz and multiplicative shift bounds -/

/-- Uniform Siegel–Walfisz bound for `gLambda` on `gPrimaryBall T` for all `T ≤ X`. -/
lemma gaussian_sw_gLambda_uniform (E B δ : ℝ) (hE : 0 < E) (hB : 0 < B) (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ T : ℕ, T ≤ X →
        ∀ c : GaussianInt, IsPrimary c → (gnorm c : ℝ) ≤ (Real.log (X : ℝ)) ^ B →
          ∀ χ : GaussianChar c, gIsPrimitive χ → IsEvenChar χ → χ ≠ 1 →
            ‖∑ k ∈ gPrimaryBall T, (gLambda k : ℂ) * gCharEval χ k‖ ≤
              C * (T : ℝ) / (Real.log (X : ℝ)) ^ E +
              C * (X : ℝ) ^ (δ / 2) * (Real.log (X : ℝ) + 1) := by
  obtain ⟨Csw, hCsw, hsw⟩ := gaussian_siegel_walfisz_primitive E (B + 1) hE (by linarith only [hB])
  have hlog_ev : ∀ᶠ x : ℝ in atTop,
      (2 / δ) ^ B ≤ (δ / 2) * Real.log x ∧ Real.exp 2 ≤ x := by
    have h1 : ∀ᶠ x : ℝ in atTop, Real.exp ((2 / δ) ^ (B + 1)) ≤ x := eventually_ge_atTop _
    have h2 : ∀ᶠ x : ℝ in atTop, Real.exp 2 ≤ x := eventually_ge_atTop _
    filter_upwards [h1, h2] with x hx1 hx2
    refine ⟨?_, hx2⟩
    have hlog := Real.log_le_log (Real.exp_pos _) hx1
    rw [Real.log_exp] at hlog
    have hpow : (2 / δ) ^ (B + 1) = (2 / δ) ^ B * (2 / δ) := by
      rw [Real.rpow_add (by positivity), Real.rpow_one]
    rw [hpow] at hlog
    have hmul : (δ / 2) * ((2 / δ) ^ B * (2 / δ)) = (2 / δ) ^ B := by
      field_simp [hδ.ne']
    nlinarith only [hlog, hmul, hδ]
  rw [Filter.eventually_atTop] at hlog_ev
  obtain ⟨X0, hX0⟩ := hlog_ev
  let N0 : ℕ := max 8 ⌈X0⌉₊
  let C1 : ℝ := max 40 (Csw * (2 / δ) ^ E)
  let C2 : ℝ := 20 * (N0 : ℝ) + 1
  refine ⟨max C1 C2, le_trans (by norm_num : (1 : ℝ) ≤ 40) (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro X hX T hTX c hcp hc_le χ hprim he hχ
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hXδ_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ (δ / 2) := Real.one_le_rpow hX1 (by linarith only [hδ])
  -- Trivial bound: ‖∑_{k ∈ gPrimaryBall T} Λ(k) χ(k)‖ ≤ 20 * T * (log X + 1)
  have htriv : ‖∑ k ∈ gPrimaryBall T, (gLambda k : ℂ) * gCharEval χ k‖ ≤
      20 * (T : ℝ) * (Real.log (X : ℝ) + 1) := by
    by_cases hT0 : T = 0
    · subst hT0
      have hempty : gPrimaryBall 0 = ∅ := by
        ext k; simp only [mem_gPrimaryBall, Finset.notMem_empty, iff_false]
        rintro ⟨hkp, hk0⟩; have := (gnorm_pos_iff k).2 (isPrimary_ne_zero hkp); omega
      simp [hempty]
    have hT1 : 1 ≤ T := Nat.one_le_iff_ne_zero.2 hT0
    calc ‖∑ k ∈ gPrimaryBall T, (gLambda k : ℂ) * gCharEval χ k‖
        ≤ ∑ k ∈ gPrimaryBall T, ‖(gLambda k : ℂ) * gCharEval χ k‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ gPrimaryBall T, (Real.log (X : ℝ) + 1) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rcases mem_gPrimaryBall.1 hk with ⟨hkp, hkT⟩
          have hk0 := isPrimary_ne_zero hkp
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gLambda_nonneg k)]
          calc gLambda k * ‖gCharEval χ k‖
              ≤ gLambda k * 1 :=
                mul_le_mul_of_nonneg_left (norm_gCharEval_le_one (isPrimary_ne_zero hcp) χ k)
                  (gLambda_nonneg k)
            _ = gLambda k := mul_one _
            _ ≤ Real.log (gnorm k : ℝ) := gLambda_le_log_gnorm hk0
            _ ≤ Real.log (X : ℝ) :=
                Real.log_le_log (by exact_mod_cast (gnorm_pos_iff k).2 hk0)
                  (by exact_mod_cast (le_trans hkT hTX) : (gnorm k : ℝ) ≤ (X : ℝ))
            _ ≤ Real.log (X : ℝ) + 1 := by linarith
      _ = ((gPrimaryBall T).card : ℝ) * (Real.log (X : ℝ) + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (20 * (T : ℝ)) * (Real.log (X : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right (card_gPrimaryBall_le_twenty hT1) (by linarith only [hlogX_pos])
      _ = 20 * (T : ℝ) * (Real.log (X : ℝ) + 1) := by ring
  by_cases hsmall : X ≤ N0
  · have hT_le : (T : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast (le_trans hTX hsmall)
    have hC2_le : C2 ≤ max C1 C2 := le_max_right _ _
    have h1 : 20 * (T : ℝ) ≤ max C1 C2 * (X : ℝ) ^ (δ / 2) := by
      calc 20 * (T : ℝ) ≤ 20 * (N0 : ℝ) := by linarith only [hT_le]
        _ ≤ C2 := by dsimp only [C2]; linarith
        _ ≤ max C1 C2 := hC2_le
        _ = max C1 C2 * 1 := (mul_one _).symm
        _ ≤ max C1 C2 * (X : ℝ) ^ (δ / 2) :=
            mul_le_mul_of_nonneg_left hXδ_ge1 (le_trans (by positivity) hC2_le)
    have hnonneg : 0 ≤ max C1 C2 * (T : ℝ) / (Real.log (X : ℝ)) ^ E := by
      have : 0 ≤ max C1 C2 := le_trans (by norm_num : (0 : ℝ) ≤ 40) (le_trans (le_max_left _ _) (le_max_left _ _))
      positivity
    calc ‖∑ k ∈ gPrimaryBall T, (gLambda k : ℂ) * gCharEval χ k‖
        ≤ 20 * (T : ℝ) * (Real.log (X : ℝ) + 1) := htriv
      _ ≤ max C1 C2 * (X : ℝ) ^ (δ / 2) * (Real.log (X : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right h1 (by linarith only [hlogX_pos])
      _ ≤ max C1 C2 * (T : ℝ) / (Real.log (X : ℝ)) ^ E +
          max C1 C2 * (X : ℝ) ^ (δ / 2) * (Real.log (X : ℝ) + 1) := by linarith only [hnonneg]
  · by_cases hTsmall : (T : ℝ) ≤ (X : ℝ) ^ (δ / 2)
    · have h40 : (40 : ℝ) ≤ max C1 C2 := le_trans (le_max_left _ _) (le_max_left _ _)
      have hnonneg : 0 ≤ max C1 C2 * (T : ℝ) / (Real.log (X : ℝ)) ^ E := by
        have : 0 ≤ max C1 C2 := by linarith only [h40]
        positivity
      calc ‖∑ k ∈ gPrimaryBall T, (gLambda k : ℂ) * gCharEval χ k‖
          ≤ 20 * (T : ℝ) * (Real.log (X : ℝ) + 1) := htriv
        _ ≤ 40 * (X : ℝ) ^ (δ / 2) * (Real.log (X : ℝ) + 1) := by
            have : 20 * (T : ℝ) ≤ 40 * (X : ℝ) ^ (δ / 2) := by linarith only [hTsmall, hXδ_ge1]
            exact mul_le_mul_of_nonneg_right this (by linarith only [hlogX_pos])
        _ ≤ max C1 C2 * (X : ℝ) ^ (δ / 2) * (Real.log (X : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h40 (by positivity))
              (by linarith only [hlogX_pos])
        _ ≤ _ := by linarith only [hnonneg]
    · push_neg at hTsmall
      have hX_ge : X0 ≤ (X : ℝ) := by
        have h1 : ⌈X0⌉₊ ≤ N0 := le_max_right _ _
        have h2 : N0 < X := Nat.lt_of_not_le hsmall
        exact (Nat.le_ceil X0).trans (by exact_mod_cast (by omega : ⌈X0⌉₊ ≤ X))
      obtain ⟨hlog_big, hX_exp2⟩ := hX0 (X : ℝ) hX_ge
      have hlogT_ge : (δ / 2) * Real.log (X : ℝ) ≤ Real.log (T : ℝ) := by
        have h := Real.log_le_log (by positivity) hTsmall.le
        rwa [Real.log_rpow hXpos] at h
      have hlogT_pos : 0 < Real.log (T : ℝ) := by
        have : 0 < (δ / 2) * Real.log (X : ℝ) := by positivity
        linarith only [this, hlogT_ge]
      have hT2 : 2 ≤ T := by
        have hlogX_ge2 : (2 : ℝ) ≤ Real.log (X : ℝ) := by
          have := Real.log_le_log (Real.exp_pos 2) hX_exp2
          rwa [Real.log_exp] at this
        have hT_gt1 : (1 : ℝ) < (T : ℝ) := lt_of_le_of_lt hXδ_ge1 hTsmall
        have : 1 < T := by exact_mod_cast hT_gt1
        omega
      have hc_T : (gnorm c : ℝ) ≤ (Real.log (T : ℝ)) ^ (B + 1) := by
        have hlogX_le : Real.log (X : ℝ) ≤ (2 / δ) * Real.log (T : ℝ) := by
          calc Real.log (X : ℝ) = (2 / δ) * ((δ / 2) * Real.log (X : ℝ)) := by field_simp [hδ.ne']
            _ ≤ (2 / δ) * Real.log (T : ℝ) := mul_le_mul_of_nonneg_left hlogT_ge (by positivity)
        calc (gnorm c : ℝ) ≤ (Real.log (X : ℝ)) ^ B := hc_le
          _ ≤ ((2 / δ) * Real.log (T : ℝ)) ^ B :=
              Real.rpow_le_rpow hlogX_pos.le hlogX_le hB.le
          _ = (2 / δ) ^ B * (Real.log (T : ℝ)) ^ B :=
              Real.mul_rpow (by positivity) hlogT_pos.le
          _ ≤ Real.log (T : ℝ) * (Real.log (T : ℝ)) ^ B :=
              mul_le_mul_of_nonneg_right (le_trans hlog_big hlogT_ge) (by positivity)
          _ = (Real.log (T : ℝ)) ^ (B + 1) := by
              rw [Real.rpow_add hlogT_pos, Real.rpow_one, mul_comm]
      have hb := hsw T hT2 c hcp hc_T χ hprim he hχ
      have hpow_le : ((δ / 2) * Real.log (X : ℝ)) ^ E ≤ (Real.log (T : ℝ)) ^ E :=
        Real.rpow_le_rpow (by positivity) hlogT_ge hE.le
      have hdiv_eq : Csw * (T : ℝ) / ((δ / 2) * Real.log (X : ℝ)) ^ E =
          (Csw * (2 / δ) ^ E) * (T : ℝ) / (Real.log (X : ℝ)) ^ E := by
        rw [Real.mul_rpow (by positivity) hlogX_pos.le]
        have hinv : ((δ / 2) ^ E)⁻¹ = (2 / δ) ^ E := by
          rw [← Real.inv_rpow (by positivity), inv_div]
        rw [div_mul_eq_div_div, div_right_comm, div_eq_mul_inv (Csw * (T : ℝ) / (Real.log (X : ℝ)) ^ E), hinv]
        ring
      have hC_le : Csw * (2 / δ) ^ E ≤ max C1 C2 := le_trans (le_max_right _ _) (le_max_left _ _)
      have hC_nn : 0 ≤ max C1 C2 := le_trans (by positivity) hC_le
      calc ‖∑ k ∈ gPrimaryBall T, (gLambda k : ℂ) * gCharEval χ k‖
          ≤ Csw * (T : ℝ) / (Real.log (T : ℝ)) ^ E := hb
        _ ≤ Csw * (T : ℝ) / ((δ / 2) * Real.log (X : ℝ)) ^ E :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le
        _ = (Csw * (2 / δ) ^ E) * (T : ℝ) / (Real.log (X : ℝ)) ^ E := hdiv_eq
        _ ≤ max C1 C2 * (T : ℝ) / (Real.log (X : ℝ)) ^ E :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le (Nat.cast_nonneg T))
              (by positivity)
        _ ≤ max C1 C2 * (T : ℝ) / (Real.log (X : ℝ)) ^ E +
            max C1 C2 * (X : ℝ) ^ (δ / 2) * (Real.log (X : ℝ) + 1) := by
            have : 0 ≤ max C1 C2 * (X : ℝ) ^ (δ / 2) * (Real.log (X : ℝ) + 1) := by positivity
            linarith only [this]

/-- Multiplicative shift bound for `gLambda (primary (h * k'))` when `2 ≤ gnorm h`. -/
lemma gLambda_shifted_sum_bound {X T : ℕ} (hX : 2 ≤ X) (hTX : T ≤ X)
    {h : GaussianInt} (hhp : IsPrimary h) (hh2 : 2 ≤ gnorm h)
    {c : GaussianInt} (hcp : IsPrimary c) (χ : GaussianChar c)
    (P : GaussianInt → Prop) [DecidablePred P] :
    ‖∑ k' ∈ gPrimaryBall (T / gnorm h),
      (if P (primary (h * k')) then (gLambda (primary (h * k')) : ℂ) else 0) * gCharEval χ k'‖ ≤
      4 * (Real.log (X : ℝ) + 1) ^ 2 := by
  have hh0 : h ≠ 0 := isPrimary_ne_zero hhp
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  -- If gLambda (primary (h * k')) ≠ 0, then h has a unique prime factor p and k' = primary (p ^ j)
  have hnotu : ¬ IsUnit h := by rw [isUnit_iff_gnorm_eq_one]; omega
  obtain ⟨p0, hp0_mem⟩ : (gPrimeFactors h).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hgn := gnorm_eq_prod_gPrimeFactors hh0
    rw [hempty, Finset.prod_empty] at hgn
    omega
  have hp0 := (mem_gPrimeFactors.1 hp0_mem).2.1
  have hp0_norm : 2 ≤ gnorm p0 := gnorm_prime_ge_two hp0.2
  -- Filter to k' where gLambda (primary (h * k')) ≠ 0
  let S := (gPrimaryBall (T / gnorm h)).filter (fun k' => gLambda (primary (h * k')) ≠ 0)
  have hS_sub : S ⊆ (Finset.range (Nat.log 2 X + 1)).image (fun j => primary (p0 ^ j)) := by
    intro k' hk'
    rcases Finset.mem_filter.1 hk' with ⟨hk'b, hlam_ne⟩
    rcases mem_gPrimaryBall.1 hk'b with ⟨hk'p, hk'norm⟩
    have hk'0 : k' ≠ 0 := isPrimary_ne_zero hk'p
    have hhk'0 : primary (h * k') ≠ 0 := isPrimary_ne_zero (isPrimary_primary (mul_ne_zero hh0 hk'0))
    -- Extract the prime p with primary(h * k') = primary(p ^ r)
    unfold gLambda at hlam_ne
    have hex : ∃ p ∈ gPrimeFactors (primary (h * k')),
        primary (h * k') = primary (p ^ gVal (primary (h * k')) p) := by
      by_contra hnone
      push_neg at hnone
      apply hlam_ne
      exact Finset.sum_eq_zero fun p hp => by rw [if_neg (hnone p hp)]
    obtain ⟨p, hp_mem, heq⟩ := hex
    have hpp := (mem_gPrimeFactors.1 hp_mem).2.1
    have hp0_in : p0 ∈ gPrimeFactors (primary (h * k')) := by
      refine mem_gPrimeFactors.2 ⟨hhk'0, hp0, ?_⟩
      rw [(primary_associated _).dvd_iff_dvd_right]
      exact dvd_mul_of_dvd_left (mem_gPrimeFactors.1 hp0_mem).2.2 k'
    have hpf_eq : gPrimeFactors (primary (h * k')) = {p} := by
      have hv_pos : 1 ≤ gVal (primary (h * k')) p :=
        (gVal_pos_iff hhk'0 hpp.2).2 (mem_gPrimeFactors.1 hp_mem).2.2
      rw [heq, gPrimeFactors_primary, gPrimeFactors_pow hpp.2.ne_zero hv_pos, gPrimeFactors_prime hpp]
    rw [hpf_eq, Finset.mem_singleton] at hp0_in
    subst hp0_in
    -- Therefore k' only has prime factor p0, so k' = primary (p0 ^ gVal k' p0)
    have hk'_pf : gPrimeFactors k' ⊆ {p0} := by
      intro q hq
      have hq_in : q ∈ gPrimeFactors (primary (h * k')) := by
        refine mem_gPrimeFactors.2 ⟨hhk'0, (mem_gPrimeFactors.1 hq).2.1, ?_⟩
        rw [(primary_associated _).dvd_iff_dvd_right]
        exact dvd_mul_of_dvd_right (mem_gPrimeFactors.1 hq).2.2 h
      rwa [hpf_eq] at hq_in
    have hk'_eq : k' = primary (p0 ^ gVal k' p0) := by
      have hass := associated_prod_gPrimeFactors k' hk'0
      by_cases hp0_k' : p0 ∈ gPrimeFactors k'
      · have hset : gPrimeFactors k' = {p0} :=
          Finset.Subset.antisymm hk'_pf (Finset.singleton_subset_iff.2 hp0_k')
        rw [hset, Finset.prod_singleton] at hass
        have hpeq := associated_iff_primary_eq.1 hass
        rwa [primary_eq_self hk'p] at hpeq
      · have hset : gPrimeFactors k' = ∅ := by
          ext q; simp only [Finset.notMem_empty, iff_false]
          intro hq
          have hqeq : q = p0 := Finset.mem_singleton.1 (hk'_pf hq)
          exact hp0_k' (hqeq ▸ hq)
        have hv0 : gVal k' p0 = 0 := by
          by_contra hne
          have hdvd := (gVal_pos_iff hk'0 hp0.2).1 (Nat.pos_of_ne_zero hne)
          exact hp0_k' (mem_gPrimeFactors.2 ⟨hk'0, hp0, hdvd⟩)
        rw [hset, Finset.prod_empty] at hass
        have hpeq := associated_iff_primary_eq.1 hass
        rw [primary_eq_self hk'p, primary_eq_self isPrimary_one] at hpeq
        rw [hv0, pow_zero, primary_eq_self isPrimary_one]
        exact hpeq
    refine Finset.mem_image.2 ⟨gVal k' p0, Finset.mem_range.2 ?_, hk'_eq.symm⟩
    have h2pow : 2 ^ gVal k' p0 ≤ X := by
      calc 2 ^ gVal k' p0 ≤ gnorm p0 ^ gVal k' p0 := Nat.pow_le_pow_left hp0_norm _
        _ = gnorm k' := by conv_rhs => rw [hk'_eq, gnorm_primary, gnorm_pow]
        _ ≤ T / gnorm h := hk'norm
        _ ≤ T := Nat.div_le_self T _
        _ ≤ X := hTX
    have hlt : gVal k' p0 ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by norm_num) h2pow
    omega
  have hcard_S : (S.card : ℝ) ≤ 2 * (Real.log (X : ℝ) + 1) := by
    have h1 : S.card ≤ Nat.log 2 X + 1 :=
      (Finset.card_le_card hS_sub).trans (Finset.card_image_le.trans (by simp))
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.exp_one_lt_d9
      have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        nlinarith only [h, hsq, Real.exp_pos (1 / 2 : ℝ)]
      have hlog := Real.log_le_log (Real.exp_pos _) h2
      rwa [Real.log_exp] at hlog
    have hpow2 : (2 : ℝ) ^ Nat.log 2 X ≤ (X : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)
    have hlog_nat : (Nat.log 2 X : ℝ) * Real.log 2 ≤ Real.log (X : ℝ) := by
      have h := Real.log_le_log (by positivity) hpow2
      rwa [Real.log_pow] at h
    have hnat_le : (Nat.log 2 X : ℝ) ≤ 2 * Real.log (X : ℝ) := by
      nlinarith only [hlog2_ge, hlog_nat]
    have h1' : (S.card : ℝ) ≤ (Nat.log 2 X : ℝ) + 1 := by exact_mod_cast h1
    linarith only [h1', hnat_le]
  calc ‖∑ k' ∈ gPrimaryBall (T / gnorm h),
        (if P (primary (h * k')) then (gLambda (primary (h * k')) : ℂ) else 0) * gCharEval χ k'‖
      ≤ ∑ k' ∈ gPrimaryBall (T / gnorm h),
          ‖(if P (primary (h * k')) then (gLambda (primary (h * k')) : ℂ) else 0) * gCharEval χ k'‖ :=
        norm_sum_le _ _
    _ = ∑ k' ∈ S,
          ‖(if P (primary (h * k')) then (gLambda (primary (h * k')) : ℂ) else 0) * gCharEval χ k'‖ := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun k' hk' hnot => ?_
        have hzero : gLambda (primary (h * k')) = 0 := by
          by_contra hne; exact hnot (Finset.mem_filter.2 ⟨hk', hne⟩)
        simp [hzero]
    _ ≤ ∑ _k' ∈ S, (Real.log (X : ℝ) + 1) := by
        refine Finset.sum_le_sum fun k' hk' => ?_
        rcases mem_gPrimaryBall.1 (Finset.mem_filter.1 hk').1 with ⟨hk'p, hk'norm⟩
        have hhk'0 : primary (h * k') ≠ 0 :=
          isPrimary_ne_zero (isPrimary_primary (mul_ne_zero hh0 (isPrimary_ne_zero hk'p)))
        rw [norm_mul]
        have h1 : ‖(if P (primary (h * k')) then (gLambda (primary (h * k')) : ℂ) else 0)‖ ≤
            Real.log (X : ℝ) + 1 := by
          split_ifs
          · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gLambda_nonneg _)]
            have hgn_le : gnorm (primary (h * k')) ≤ X := by
              rw [gnorm_primary, gnorm_mul, mul_comm]
              exact ((Nat.le_div_iff_mul_le (by omega : 0 < gnorm h)).1 hk'norm).trans hTX
            calc gLambda (primary (h * k'))
                ≤ Real.log (gnorm (primary (h * k')) : ℝ) := gLambda_le_log_gnorm hhk'0
              _ ≤ Real.log (X : ℝ) :=
                  Real.log_le_log (by exact_mod_cast (gnorm_pos_iff _).2 hhk'0)
                    (by exact_mod_cast hgn_le : (gnorm (primary (h * k')) : ℝ) ≤ (X : ℝ))
              _ ≤ Real.log (X : ℝ) + 1 := by linarith
          · rw [norm_zero]; linarith only [hlogX_pos]
        calc ‖_‖ * ‖gCharEval χ k'‖ ≤ (Real.log (X : ℝ) + 1) * 1 :=
              mul_le_mul h1 (norm_gCharEval_le_one (isPrimary_ne_zero hcp) χ k') (norm_nonneg _)
                (by linarith only [hlogX_pos])
          _ = Real.log (X : ℝ) + 1 := mul_one _
    _ = (S.card : ℝ) * (Real.log (X : ℝ) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (Real.log (X : ℝ) + 1)) * (Real.log (X : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right hcard_S (by linarith only [hlogX_pos])
    _ ≤ 4 * (Real.log (X : ℝ) + 1) ^ 2 := by nlinarith only [hlogX_pos]

/-- Uniform Siegel–Walfisz bound for unweighted primary primes `∑_{p ∈ gPrimaryPrimes T} χ(p)`. -/
lemma gaussian_sw_primaryPrimes_uniform (E B δ : ℝ) (hE : 0 < E) (hB : 0 < B)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ T : ℕ, T ≤ X →
        ∀ c : GaussianInt, IsPrimary c → (gnorm c : ℝ) ≤ (Real.log (X : ℝ)) ^ B →
          ∀ χ : GaussianChar c, gIsPrimitive χ → IsEvenChar χ → χ ≠ 1 →
            ‖∑ p ∈ gPrimaryPrimes T, gCharEval χ p‖ ≤
              C * (T : ℝ) / (Real.log (X : ℝ)) ^ E +
              C * (X : ℝ) ^ (δ / 2) * (Real.log (X : ℝ) + 1) := by
  obtain ⟨Csw, hCsw, hsw⟩ := gaussian_siegel_walfisz_primitive (E + 1) (B + 1)
    (by linarith only [hE]) (by linarith only [hB])
  have hev1 := OAI.LargePrimeGaps.eventually_log_rpow_le_rpow (E + 3) (by positivity : (0 : ℝ) < δ / 16)
  have hev2 : ∀ᶠ x : ℝ in atTop,
      (8 / δ) ^ B ≤ (δ / 8) * Real.log x ∧ Real.exp 4 ≤ x ∧ (16 : ℝ) ≤ x ^ (δ / 2) := by
    have h1 : ∀ᶠ x : ℝ in atTop, Real.exp ((8 / δ) ^ (B + 1)) ≤ x := eventually_ge_atTop _
    have h2 : ∀ᶠ x : ℝ in atTop, Real.exp 4 ≤ x := eventually_ge_atTop _
    have h3 : ∀ᶠ x : ℝ in atTop, (16 : ℝ) ^ (2 / δ) ≤ x := eventually_ge_atTop _
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    refine ⟨?_, hx2, ?_⟩
    · have hlog := Real.log_le_log (Real.exp_pos _) hx1
      rw [Real.log_exp] at hlog
      have hpow : (8 / δ) ^ (B + 1) = (8 / δ) ^ B * (8 / δ) := by
        rw [Real.rpow_add (by positivity), Real.rpow_one]
      rw [hpow] at hlog
      have hmul : (δ / 8) * ((8 / δ) ^ B * (8 / δ)) = (8 / δ) ^ B := by field_simp [hδ.ne']
      nlinarith only [hlog, hmul, hδ]
    · have := Real.rpow_le_rpow (by positivity) hx3 (by positivity : (0 : ℝ) ≤ δ / 2)
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 16)] at this
      have hmul : (2 / δ) * (δ / 2) = 1 := by field_simp [hδ.ne']
      rw [hmul, Real.rpow_one] at this
      exact this
  have hev := hev1.and hev2
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X0, hX0⟩ := hev
  let N0 : ℕ := max 16 ⌈X0⌉₊
  let Cbig : ℝ := max 40 (1000 * (Csw + 40) * ((8 / δ) ^ (E + 3) + 1))
  let Csmall : ℝ := 20 * (N0 : ℝ) + 1
  refine ⟨max Cbig Csmall, le_trans (by norm_num : (1 : ℝ) ≤ 40)
    (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro X hX T hTX c hcp hc_le χ hprim he hχ
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hXδ_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ (δ / 2) := Real.one_le_rpow hX1 (by linarith only [hδ])
  have hC_ge40 : (40 : ℝ) ≤ max Cbig Csmall := le_trans (le_max_left _ _) (le_max_left _ _)
  have htriv : ‖∑ p ∈ gPrimaryPrimes T, gCharEval χ p‖ ≤ 20 * (T : ℝ) := by
    by_cases hT0 : T = 0
    · subst hT0
      have hempty : gPrimaryPrimes 0 = ∅ := by
        ext p; simp only [mem_gPrimaryPrimes, Finset.notMem_empty, iff_false]
        rintro ⟨hp, h0⟩; have := gnorm_prime_ge_two hp.2; omega
      simp [hempty]
    calc ‖∑ p ∈ gPrimaryPrimes T, gCharEval χ p‖
        ≤ ∑ p ∈ gPrimaryPrimes T, ‖gCharEval χ p‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ gPrimaryPrimes T, (1 : ℝ) :=
          Finset.sum_le_sum fun p _ => norm_gCharEval_le_one (isPrimary_ne_zero hcp) χ p
      _ = ((gPrimaryPrimes T).card : ℝ) := by simp
      _ ≤ ((gPrimaryBall T).card : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      _ ≤ 20 * (T : ℝ) := card_gPrimaryBall_le_twenty (Nat.one_le_iff_ne_zero.2 hT0)
  by_cases hsmall : X ≤ N0
  · have hT_le : (T : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast (le_trans hTX hsmall)
    have hCs : Csmall ≤ max Cbig Csmall := le_max_right _ _
    have hnonneg : 0 ≤ max Cbig Csmall * (T : ℝ) / (Real.log (X : ℝ)) ^ E := by positivity
    calc ‖∑ p ∈ gPrimaryPrimes T, gCharEval χ p‖
        ≤ 20 * (T : ℝ) := htriv
      _ ≤ Csmall := by dsimp only [Csmall]; linarith only [hT_le]
      _ ≤ max Cbig Csmall := hCs
      _ ≤ max Cbig Csmall * (X : ℝ) ^ (δ / 2) * (Real.log (X : ℝ) + 1) := by
          have hprod : 1 ≤ (X : ℝ) ^ (δ / 2) * (Real.log (X : ℝ) + 1) := by
            nlinarith only [hXδ_ge1, hlogX_pos]
          nlinarith only [hprod, hC_ge40]
      _ ≤ _ := by linarith only [hnonneg]
  · by_cases hTsmall : (T : ℝ) ≤ (X : ℝ) ^ (δ / 2)
    · have hnonneg : 0 ≤ max Cbig Csmall * (T : ℝ) / (Real.log (X : ℝ)) ^ E := by positivity
      calc ‖∑ p ∈ gPrimaryPrimes T, gCharEval χ p‖
          ≤ 20 * (T : ℝ) := htriv
        _ ≤ 40 * (X : ℝ) ^ (δ / 2) * (Real.log (X : ℝ) + 1) := by
            nlinarith only [hTsmall, hXδ_ge1, hlogX_pos]
        _ ≤ max Cbig Csmall * (X : ℝ) ^ (δ / 2) * (Real.log (X : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge40 (by positivity))
              (by linarith only [hlogX_pos])
        _ ≤ _ := by linarith only [hnonneg]
    · push_neg at hTsmall
      have hX_ge : X0 ≤ (X : ℝ) :=
        (Nat.le_ceil X0).trans (by
          have h1 : N0 < X := Nat.lt_of_not_le hsmall
          have h2 : ⌈X0⌉₊ ≤ N0 := le_max_right _ _
          exact_mod_cast (by omega : ⌈X0⌉₊ ≤ X))
      obtain ⟨hlog_pow_le, hlog_big, hX_exp4, hXδ_ge16⟩ := hX0 (X : ℝ) hX_ge
      have hlogX_ge4 : (4 : ℝ) ≤ Real.log (X : ℝ) := by
        have := Real.log_le_log (Real.exp_pos 4) hX_exp4
        rwa [Real.log_exp] at this
      have hT16 : 16 ≤ T := by
        have h : (16 : ℝ) < (T : ℝ) := lt_of_le_of_lt hXδ_ge16 hTsmall
        have : 16 < T := by exact_mod_cast h
        omega
      let M : ℕ := Nat.sqrt T
      have hM_ge4 : 4 ≤ M := by
        dsimp only [M]; rw [Nat.le_sqrt]; omega
      have hMT : M < T := by
        dsimp only [M]; have hsq := Nat.sqrt_le T; nlinarith only [hsq, hT16, hM_ge4]
      have hM_real_le : (M : ℝ) ≤ Real.sqrt (T : ℝ) := by
        have hsq : ((M : ℝ)) ^ 2 ≤ (T : ℝ) := by
          rw [sq]; exact_mod_cast Nat.sqrt_le T
        calc (M : ℝ) = Real.sqrt ((M : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg M)).symm
          _ ≤ Real.sqrt (T : ℝ) := Real.sqrt_le_sqrt hsq
      have hsplit : ∑ p ∈ gPrimaryPrimes T, gCharEval χ p =
          (∑ p ∈ gPrimaryPrimes M, gCharEval χ p) +
          ∑ p ∈ (gPrimaryPrimes T).filter (fun p => M < gnorm p), gCharEval χ p := by
        have hsub : gPrimaryPrimes M ⊆ gPrimaryPrimes T := fun p hp =>
          mem_gPrimaryPrimes.2 ⟨(mem_gPrimaryPrimes.1 hp).1, le_trans (mem_gPrimaryPrimes.1 hp).2 hMT.le⟩
        rw [← Finset.sum_sdiff hsub, add_comm]
        congr 1
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext p; simp only [Finset.mem_sdiff, Finset.mem_filter, mem_gPrimaryPrimes]
        constructor
        · rintro ⟨⟨hp, hle⟩, hnot⟩; exact ⟨⟨hp, hle⟩, by by_contra h; exact hnot ⟨hp, by omega⟩⟩
        · rintro ⟨⟨hp, hle⟩, hgt⟩; exact ⟨⟨hp, hle⟩, fun h => by omega⟩
      -- Bound for S(n) = ∑_{p ∈ gPrimaryPrimes n} log(N(p)) * χ(p) for all n ∈ [M, T]
      let S : ℕ → ℂ := fun n => ∑ p ∈ gPrimaryPrimes n, (Real.log (gnorm p : ℝ) : ℂ) * gCharEval χ p
      have hXδ4_ge4 : (4 : ℝ) ≤ (X : ℝ) ^ (δ / 4) := by
        have hsq : ((X : ℝ) ^ (δ / 4)) ^ 2 = (X : ℝ) ^ (δ / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; congr 1; push_cast; ring
        nlinarith only [hsq, hXδ_ge16, Real.rpow_nonneg hXpos.le (δ / 4)]
      have hn_ge_X8 : ∀ n : ℕ, M ≤ n → (X : ℝ) ^ (δ / 8) ≤ (n : ℝ) := by
        intro n hnM
        have hMsq : (T : ℝ) / 2 ≤ ((M : ℝ)) ^ 2 := by
          have hlt : (T : ℝ) < ((M : ℝ) + 1) ^ 2 := by
            have h1 : T < (M + 1) * (M + 1) := Nat.lt_succ_sqrt T
            have h2 : (T : ℝ) < ((M + 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) := by exact_mod_cast h1
            push_cast at h2; nlinarith only [h2]
          have hM4 : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge4
          nlinarith only [hlt, hM4]
        have hX_split : (X : ℝ) ^ (δ / 4) ≤ (X : ℝ) ^ (δ / 2) / 2 := by
          have hmul : (X : ℝ) ^ (δ / 4) * (X : ℝ) ^ (δ / 4) = (X : ℝ) ^ (δ / 2) := by
            rw [← Real.rpow_add hXpos]; congr 1; ring
          nlinarith only [hmul, hXδ4_ge4]
        have hsq_eq : ((X : ℝ) ^ (δ / 8)) ^ 2 = (X : ℝ) ^ (δ / 4) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; congr 1; push_cast; ring
        have hnM' : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnM
        have hn_sq : ((X : ℝ) ^ (δ / 8)) ^ 2 ≤ (n : ℝ) ^ 2 := by
          have : (M : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg M) hnM' 2
          linarith only [hsq_eq, hX_split, hTsmall, hMsq, this]
        nlinarith only [hn_sq, Real.rpow_nonneg hXpos.le (δ / 8), Nat.cast_nonneg (α := ℝ) n]
      have hlogn_ge : ∀ n : ℕ, M ≤ n → (δ / 8) * Real.log (X : ℝ) ≤ Real.log (n : ℝ) := by
        intro n hnM
        have h := Real.log_le_log (by positivity) (hn_ge_X8 n hnM)
        rwa [Real.log_rpow hXpos] at h
      have hS_bound : ∀ n : ℕ, M ≤ n → n ≤ T →
          ‖S n‖ ≤ (Csw + 40) * (n : ℝ) / ((δ / 8) * Real.log (X : ℝ)) ^ (E + 1) := by
        intro n hnM hnT
        have hn4 : 4 ≤ n := le_trans hM_ge4 hnM
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hln := hlogn_ge n hnM
        have hln_pos : 0 < Real.log (n : ℝ) := by
          have : 0 < (δ / 8) * Real.log (X : ℝ) := by positivity
          linarith only [this, hln]
        have hln_le : Real.log (n : ℝ) ≤ Real.log (X : ℝ) :=
          Real.log_le_log hn_pos (by exact_mod_cast (le_trans hnT hTX) : (n : ℝ) ≤ (X : ℝ))
        have hc_n : (gnorm c : ℝ) ≤ (Real.log (n : ℝ)) ^ (B + 1) := by
          have hlogX_le : Real.log (X : ℝ) ≤ (8 / δ) * Real.log (n : ℝ) := by
            calc Real.log (X : ℝ) = (8 / δ) * ((δ / 8) * Real.log (X : ℝ)) := by field_simp [hδ.ne']
              _ ≤ (8 / δ) * Real.log (n : ℝ) := mul_le_mul_of_nonneg_left hln (by positivity)
          calc (gnorm c : ℝ) ≤ (Real.log (X : ℝ)) ^ B := hc_le
            _ ≤ ((8 / δ) * Real.log (n : ℝ)) ^ B := Real.rpow_le_rpow hlogX_pos.le hlogX_le hB.le
            _ = (8 / δ) ^ B * (Real.log (n : ℝ)) ^ B := Real.mul_rpow (by positivity) hln_pos.le
            _ ≤ Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ B :=
                mul_le_mul_of_nonneg_right (le_trans hlog_big hln) (by positivity)
            _ = (Real.log (n : ℝ)) ^ (B + 1) := by
                rw [Real.rpow_add hln_pos, Real.rpow_one, mul_comm]
        have hpsi_sw := hsw n (by omega) c hcp hc_n χ hprim he hχ
        have hdiff_pp : ‖S n - ∑ z ∈ gPrimaryBall n, (gLambda z : ℂ) * gCharEval χ z‖ ≤
            40 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
          have hsub : gPrimaryPrimes n ⊆ gPrimaryBall n := Finset.filter_subset _ _
          have heq : ∑ z ∈ gPrimaryBall n, (gLambda z : ℂ) * gCharEval χ z - S n =
              ∑ z ∈ gPrimaryBall n \ gPrimaryPrimes n, (gLambda z : ℂ) * gCharEval χ z := by
            dsimp only [S]
            rw [← Finset.sum_sdiff hsub]
            have hpr : ∑ p ∈ gPrimaryPrimes n, (gLambda p : ℂ) * gCharEval χ p =
                ∑ p ∈ gPrimaryPrimes n, (Real.log (gnorm p : ℝ) : ℂ) * gCharEval χ p :=
              Finset.sum_congr rfl fun p hp => by rw [gLambda_prime (mem_gPrimaryPrimes.1 hp).1]
            rw [hpr]; ring
          rw [norm_sub_rev, heq]
          have hstep : ‖∑ z ∈ gPrimaryBall n \ gPrimaryPrimes n, (gLambda z : ℂ) * gCharEval χ z‖ ≤
              gPsi n - gTheta n := by
            have hgt : gPsi n - gTheta n = ∑ z ∈ gPrimaryBall n \ gPrimaryPrimes n, gLambda z := by
              unfold gPsi gTheta
              rw [← Finset.sum_sdiff hsub]
              have hpr : ∑ p ∈ gPrimaryPrimes n, gLambda p = ∑ p ∈ gPrimaryPrimes n, Real.log (gnorm p : ℝ) :=
                Finset.sum_congr rfl fun p hp => gLambda_prime (mem_gPrimaryPrimes.1 hp).1
              linarith only [hpr]
            rw [hgt]
            calc ‖∑ z ∈ gPrimaryBall n \ gPrimaryPrimes n, (gLambda z : ℂ) * gCharEval χ z‖
                ≤ ∑ z ∈ gPrimaryBall n \ gPrimaryPrimes n, ‖(gLambda z : ℂ) * gCharEval χ z‖ := norm_sum_le _ _
              _ ≤ ∑ z ∈ gPrimaryBall n \ gPrimaryPrimes n, gLambda z := by
                  refine Finset.sum_le_sum fun z _ => ?_
                  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gLambda_nonneg z)]
                  exact mul_le_of_le_one_right (gLambda_nonneg z) (norm_gCharEval_le_one (isPrimary_ne_zero hcp) χ z)
          exact hstep.trans (gPsi_sub_gTheta_le n (by omega)).2
        have hsqrt_n_ge : (Real.log (X : ℝ)) ^ (E + 3) ≤ Real.sqrt (n : ℝ) := by
          have h1 : (X : ℝ) ^ (δ / 16) ≤ Real.sqrt (n : ℝ) := by
            have hsq : ((X : ℝ) ^ (δ / 16)) ^ 2 = (X : ℝ) ^ (δ / 8) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; congr 1; push_cast; ring
            have := hn_ge_X8 n hnM
            rw [← Real.sq_sqrt hn_pos.le] at this
            nlinarith only [hsq, this, Real.rpow_nonneg hXpos.le (δ / 16), Real.sqrt_nonneg (n : ℝ)]
          exact hlog_pow_le.trans h1
        have hpp_le : 40 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤
            40 * (n : ℝ) / ((δ / 8) * Real.log (X : ℝ)) ^ (E + 1) := by
          have h1 : Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (n : ℝ) / (Real.log (X : ℝ)) ^ (E + 1) := by
            rw [le_div_iff₀ (by positivity)]
            have hmul : (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ (E + 1) = (Real.log (X : ℝ)) ^ (E + 3) := by
              rw [← Real.rpow_natCast (Real.log (X : ℝ)) 2, ← Real.rpow_add hlogX_pos]
              congr 1; push_cast; ring
            have hln2 : (Real.log (n : ℝ)) ^ 2 ≤ (Real.log (X : ℝ)) ^ 2 :=
              pow_le_pow_left₀ hln_pos.le hln_le 2
            calc Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ (E + 1)
                ≤ Real.sqrt (n : ℝ) * (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ (E + 1) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hln2 (Real.sqrt_nonneg _)) (by positivity)
              _ = Real.sqrt (n : ℝ) * (Real.log (X : ℝ)) ^ (E + 3) := by rw [mul_assoc, hmul]
              _ ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
                  mul_le_mul_of_nonneg_left hsqrt_n_ge (Real.sqrt_nonneg _)
              _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
          have h2 : (n : ℝ) / (Real.log (X : ℝ)) ^ (E + 1) ≤
              (n : ℝ) / ((δ / 8) * Real.log (X : ℝ)) ^ (E + 1) := by
            refine div_le_div_of_nonneg_left hn_pos.le (by positivity) ?_
            refine Real.rpow_le_rpow (by positivity) ?_ (by linarith only [hE])
            nlinarith only [hδ1, hlogX_pos]
          calc 40 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2
              = 40 * (Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2) := by ring
            _ ≤ 40 * ((n : ℝ) / ((δ / 8) * Real.log (X : ℝ)) ^ (E + 1)) :=
                mul_le_mul_of_nonneg_left (h1.trans h2) (by norm_num)
            _ = 40 * (n : ℝ) / ((δ / 8) * Real.log (X : ℝ)) ^ (E + 1) := by ring
        have hsw_le : Csw * (n : ℝ) / (Real.log (n : ℝ)) ^ (E + 1) ≤
            Csw * (n : ℝ) / ((δ / 8) * Real.log (X : ℝ)) ^ (E + 1) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (Real.rpow_le_rpow (by positivity) hln (by linarith only [hE]))
        have htri : ‖S n‖ ≤ ‖S n - ∑ z ∈ gPrimaryBall n, (gLambda z : ℂ) * gCharEval χ z‖ +
            ‖∑ z ∈ gPrimaryBall n, (gLambda z : ℂ) * gCharEval χ z‖ := by
          have := norm_add_le (S n - ∑ z ∈ gPrimaryBall n, (gLambda z : ℂ) * gCharEval χ z)
            (∑ z ∈ gPrimaryBall n, (gLambda z : ℂ) * gCharEval χ z)
          simpa using this
        have hcomb : Csw * (n : ℝ) / ((δ / 8) * Real.log (X : ℝ)) ^ (E + 1) +
            40 * (n : ℝ) / ((δ / 8) * Real.log (X : ℝ)) ^ (E + 1) =
            (Csw + 40) * (n : ℝ) / ((δ / 8) * Real.log (X : ℝ)) ^ (E + 1) := by ring
        linarith only [htri, hdiff_pp, hpsi_sw, hpp_le, hsw_le, hcomb]
      -- Abel summation helper for any real-linear coordinate proj : ℂ →+ ℝ (Re or Im)
      let Dden : ℝ := ((δ / 8) * Real.log (X : ℝ)) ^ (E + 1)
      have hDden_pos : 0 < Dden := by dsimp only [Dden]; positivity
      have hcoord : ∀ (proj : ℂ → ℝ),
          (∀ x y : ℂ, proj (x + y) = proj x + proj y) →
          (∀ s : Finset GaussianInt, ∀ f : GaussianInt → ℂ, proj (∑ x ∈ s, f x) = ∑ x ∈ s, proj (f x)) →
          (∀ (r : ℝ) (z : ℂ), proj ((r : ℂ) * z) = r * proj z) →
          (∀ z : ℂ, |proj z| ≤ ‖z‖) →
          |proj (∑ p ∈ (gPrimaryPrimes T).filter (fun p => M < gnorm p), gCharEval χ p)| ≤
            20 * (Csw + 40) * (8 / δ) ^ (E + 3) * (T : ℝ) / (Real.log (X : ℝ)) ^ E := by
        intro proj hadd_p hsum_p hmul_p habs_p
        let Sp : ℕ → ℝ := fun n => proj (S n)
        have hfib : proj (∑ p ∈ (gPrimaryPrimes T).filter (fun p => M < gnorm p), gCharEval χ p) =
            ∑ n ∈ Finset.Icc (M + 1) T, (Sp n - Sp (n - 1)) * (1 / Real.log (n : ℝ)) := by
          rw [hsum_p]
          have hpart : ∑ p ∈ (gPrimaryPrimes T).filter (fun p => M < gnorm p), proj (gCharEval χ p) =
              ∑ n ∈ Finset.Icc (M + 1) T,
                ∑ p ∈ ((gPrimaryPrimes T).filter (fun p => M < gnorm p)).filter (fun p => gnorm p = n),
                  proj (gCharEval χ p) := by
            symm
            refine Finset.sum_fiberwise_of_maps_to (fun p hp => ?_) _
            rcases Finset.mem_filter.1 hp with ⟨hpb, hgt⟩
            exact Finset.mem_Icc.2 ⟨by omega, (mem_gPrimaryPrimes.1 hpb).2⟩
          rw [hpart]
          refine Finset.sum_congr rfl fun n hn => ?_
          have hnM1 : M + 1 ≤ n := (Finset.mem_Icc.1 hn).1
          have hnT : n ≤ T := (Finset.mem_Icc.1 hn).2
          have hn2 : 2 ≤ n := by omega
          have hlogn_ne : Real.log (n : ℝ) ≠ 0 :=
            (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
          have hsub : gPrimaryPrimes (n - 1) ⊆ gPrimaryPrimes n := fun p hp =>
            mem_gPrimaryPrimes.2 ⟨(mem_gPrimaryPrimes.1 hp).1, by have := (mem_gPrimaryPrimes.1 hp).2; omega⟩
          have hsdiff : ((gPrimaryPrimes T).filter (fun p => M < gnorm p)).filter (fun p => gnorm p = n) =
              gPrimaryPrimes n \ gPrimaryPrimes (n - 1) := by
            ext p; simp only [Finset.mem_filter, Finset.mem_sdiff, mem_gPrimaryPrimes]
            constructor
            · rintro ⟨⟨⟨hp, _⟩, _⟩, rfl⟩; exact ⟨⟨hp, le_rfl⟩, fun h => by omega⟩
            · rintro ⟨⟨hp, hle⟩, hnot⟩
              refine ⟨⟨⟨hp, le_trans hle hnT⟩, ?_⟩, ?_⟩
              · by_contra hleM; exact hnot ⟨hp, by omega⟩
              · by_contra hne; exact hnot ⟨hp, by omega⟩
          have hSp_diff : Sp n - Sp (n - 1) =
              Real.log (n : ℝ) * ∑ p ∈ gPrimaryPrimes n \ gPrimaryPrimes (n - 1), proj (gCharEval χ p) := by
            dsimp only [Sp, S]
            rw [← Finset.sum_sdiff hsub, hadd_p, hsum_p, hsum_p]
            have hadd : ∑ p ∈ gPrimaryPrimes n \ gPrimaryPrimes (n - 1),
                proj ((Real.log (gnorm p : ℝ) : ℂ) * gCharEval χ p) +
                ∑ p ∈ gPrimaryPrimes (n - 1), proj ((Real.log (gnorm p : ℝ) : ℂ) * gCharEval χ p) -
                ∑ p ∈ gPrimaryPrimes (n - 1), proj ((Real.log (gnorm p : ℝ) : ℂ) * gCharEval χ p) =
                ∑ p ∈ gPrimaryPrimes n \ gPrimaryPrimes (n - 1),
                  proj ((Real.log (gnorm p : ℝ) : ℂ) * gCharEval χ p) := by ring
            rw [hadd, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [← hsdiff] at hp
            rw [hmul_p, (Finset.mem_filter.1 hp).2]
          rw [hsdiff, hSp_diff]
          field_simp [hlogn_ne]
        rw [hfib, abel_sum_diff Sp (fun n => 1 / Real.log (n : ℝ)) (by omega) (by omega), Nat.add_sub_cancel]
        have hSp_le : ∀ n : ℕ, M ≤ n → n ≤ T → |Sp n| ≤ (Csw + 40) * (n : ℝ) / Dden := by
          intro n hnM hnT
          exact (habs_p (S n)).trans (hS_bound n hnM hnT)
        have hlog_inv_le : ∀ n : ℕ, M ≤ n → 1 / Real.log (n : ℝ) ≤ (8 / δ) / Real.log (X : ℝ) := by
          intro n hnM
          have hln := hlogn_ge n hnM
          have hpos : 0 < (δ / 8) * Real.log (X : ℝ) := by positivity
          calc 1 / Real.log (n : ℝ) ≤ 1 / ((δ / 8) * Real.log (X : ℝ)) :=
                one_div_le_one_div_of_le hpos hln
            _ = (8 / δ) / Real.log (X : ℝ) := by field_simp [hδ.ne', hlogX_pos.ne']
        have hT_term : |Sp T * (1 / Real.log (T : ℝ))| ≤
            (Csw + 40) * (8 / δ) ^ (E + 2) * (T : ℝ) / (Real.log (X : ℝ)) ^ (E + 2) := by
          have hlnT : 0 < Real.log (T : ℝ) := by
            have := hlogn_ge T hMT.le; linarith only [this, (by positivity : 0 < (δ / 8) * Real.log (X : ℝ))]
          rw [abs_mul, abs_of_pos (one_div_pos.2 hlnT)]
          calc |Sp T| * (1 / Real.log (T : ℝ))
              ≤ ((Csw + 40) * (T : ℝ) / Dden) * ((8 / δ) / Real.log (X : ℝ)) :=
                mul_le_mul (hSp_le T hMT.le le_rfl) (hlog_inv_le T hMT.le) (by positivity) (by positivity)
            _ = (Csw + 40) * (8 / δ) ^ (E + 2) * (T : ℝ) / (Real.log (X : ℝ)) ^ (E + 2) := by
                dsimp only [Dden]
                rw [Real.mul_rpow (by positivity) hlogX_pos.le]
                have hinv : ((δ / 8) ^ (E + 1))⁻¹ = (8 / δ) ^ (E + 1) := by
                  rw [← Real.inv_rpow (by positivity), inv_div]
                have hp1 : (8 / δ) ^ (E + 1) * (8 / δ) = (8 / δ) ^ (E + 2) := by
                  rw [← Real.rpow_add_one (by positivity)]; congr 1; ring
                have hp2 : (Real.log (X : ℝ)) ^ (E + 1) * Real.log (X : ℝ) = (Real.log (X : ℝ)) ^ (E + 2) := by
                  rw [← Real.rpow_add_one hlogX_pos.ne']; congr 1; ring
                rw [div_mul_div_comm, ← hp2]
                have h1 : ((Csw + 40) * (T : ℝ) * (8 / δ)) /
                    ((δ / 8) ^ (E + 1) * (Real.log (X : ℝ)) ^ (E + 1) * Real.log (X : ℝ)) =
                    (Csw + 40) * (((δ / 8) ^ (E + 1))⁻¹ * (8 / δ)) * (T : ℝ) /
                    ((Real.log (X : ℝ)) ^ (E + 1) * Real.log (X : ℝ)) := by
                  rw [div_eq_mul_inv, div_eq_mul_inv]; ring
                rw [h1, hinv, hp1]
        have hM_term : |Sp M * (1 / Real.log ((M + 1 : ℕ) : ℝ))| ≤
            (Csw + 40) * (8 / δ) ^ (E + 2) * (T : ℝ) / (Real.log (X : ℝ)) ^ (E + 2) := by
          have hlnM1 : 0 < Real.log ((M + 1 : ℕ) : ℝ) := by
            have := hlogn_ge (M + 1) (by omega); linarith only [this, (by positivity : 0 < (δ / 8) * Real.log (X : ℝ))]
          rw [abs_mul, abs_of_pos (one_div_pos.2 hlnM1)]
          have hMT' : (M : ℝ) ≤ (T : ℝ) := by exact_mod_cast hMT.le
          have hSpM : |Sp M| ≤ (Csw + 40) * (T : ℝ) / Dden :=
            (hSp_le M le_rfl hMT.le).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hMT' (by positivity)) hDden_pos.le)
          calc |Sp M| * (1 / Real.log ((M + 1 : ℕ) : ℝ))
              ≤ ((Csw + 40) * (T : ℝ) / Dden) * ((8 / δ) / Real.log (X : ℝ)) :=
                mul_le_mul hSpM (hlog_inv_le (M + 1) (by omega)) (by positivity) (by positivity)
            _ = (Csw + 40) * (8 / δ) ^ (E + 2) * (T : ℝ) / (Real.log (X : ℝ)) ^ (E + 2) := by
                dsimp only [Dden]
                rw [Real.mul_rpow (by positivity) hlogX_pos.le]
                have hinv : ((δ / 8) ^ (E + 1))⁻¹ = (8 / δ) ^ (E + 1) := by
                  rw [← Real.inv_rpow (by positivity), inv_div]
                have hp1 : (8 / δ) ^ (E + 1) * (8 / δ) = (8 / δ) ^ (E + 2) := by
                  rw [← Real.rpow_add_one (by positivity)]; congr 1; ring
                have hp2 : (Real.log (X : ℝ)) ^ (E + 1) * Real.log (X : ℝ) = (Real.log (X : ℝ)) ^ (E + 2) := by
                  rw [← Real.rpow_add_one hlogX_pos.ne']; congr 1; ring
                rw [div_mul_div_comm, ← hp2]
                have h1 : ((Csw + 40) * (T : ℝ) * (8 / δ)) /
                    ((δ / 8) ^ (E + 1) * (Real.log (X : ℝ)) ^ (E + 1) * Real.log (X : ℝ)) =
                    (Csw + 40) * (((δ / 8) ^ (E + 1))⁻¹ * (8 / δ)) * (T : ℝ) /
                    ((Real.log (X : ℝ)) ^ (E + 1) * Real.log (X : ℝ)) := by
                  rw [div_eq_mul_inv, div_eq_mul_inv]; ring
                rw [h1, hinv, hp1]
        have hIco_term : |∑ n ∈ Finset.Ico (M + 1) T,
              Sp n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))| ≤
            (Csw + 40) * (8 / δ) ^ (E + 3) * (T : ℝ) / (Real.log (X : ℝ)) ^ (E + 3) := by
          calc |∑ n ∈ Finset.Ico (M + 1) T,
                Sp n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))|
              ≤ ∑ n ∈ Finset.Ico (M + 1) T,
                  |Sp n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _n ∈ Finset.Ico (M + 1) T,
                  (Csw + 40) * (8 / δ) ^ (E + 3) / (Real.log (X : ℝ)) ^ (E + 3) := by
                refine Finset.sum_le_sum fun n hn => ?_
                have hnM1 : M + 1 ≤ n := (Finset.mem_Ico.1 hn).1
                have hnT : n < T := (Finset.mem_Ico.1 hn).2
                have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
                have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + 1)
                have hln := hlogn_ge n (by omega)
                have hln_pos : 0 < Real.log (n : ℝ) := by
                  have : 0 < (δ / 8) * Real.log (X : ℝ) := by positivity
                  linarith only [this, hln]
                have hln1_ge : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
                  Real.log_le_log hn_pos (by exact_mod_cast (by omega : n ≤ n + 1))
                have hdiff_nn : 0 ≤ 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) := by
                  have := one_div_le_one_div_of_le hln_pos hln1_ge
                  linarith only [this]
                have hdiff_le : 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) ≤
                    1 / ((n : ℝ) * (Real.log (n : ℝ)) ^ 2) := by
                  have hsub_log : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
                    rw [← Real.log_div hn1_pos.ne' hn_pos.ne']
                    have h1 := Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
                    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
                    have h2 : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
                      field_simp [hn_pos.ne']; linarith only [hcast]
                    linarith only [h1, h2]
                  have hrew : 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) =
                      (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) /
                        (Real.log (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) := by
                    have hln1_pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) := lt_of_lt_of_le hln_pos hln1_ge
                    field_simp [hln_pos.ne', hln1_pos.ne']
                  rw [hrew]
                  have hden : (Real.log (n : ℝ)) ^ 2 ≤ Real.log (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) := by
                    rw [sq]; exact mul_le_mul_of_nonneg_left hln1_ge hln_pos.le
                  calc (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) /
                        (Real.log (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ))
                      ≤ (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / (Real.log (n : ℝ)) ^ 2 :=
                        div_le_div_of_nonneg_left (sub_nonneg.2 hln1_ge) (sq_pos_of_pos hln_pos) hden
                    _ ≤ (1 / (n : ℝ)) / (Real.log (n : ℝ)) ^ 2 :=
                        div_le_div_of_nonneg_right hsub_log (sq_nonneg _)
                    _ = 1 / ((n : ℝ) * (Real.log (n : ℝ)) ^ 2) := by field_simp [hn_pos.ne', hln_pos.ne']
                have hdiff_X : 1 / ((n : ℝ) * (Real.log (n : ℝ)) ^ 2) ≤
                    (8 / δ) ^ 2 / ((n : ℝ) * (Real.log (X : ℝ)) ^ 2) := by
                  have hsq_le : ((δ / 8) * Real.log (X : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 :=
                    pow_le_pow_left₀ (by positivity) hln 2
                  calc 1 / ((n : ℝ) * (Real.log (n : ℝ)) ^ 2)
                      ≤ 1 / ((n : ℝ) * ((δ / 8) * Real.log (X : ℝ)) ^ 2) :=
                        one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hsq_le hn_pos.le)
                    _ = (8 / δ) ^ 2 / ((n : ℝ) * (Real.log (X : ℝ)) ^ 2) := by
                        field_simp [hn_pos.ne', hlogX_pos.ne', hδ.ne']
                rw [abs_mul, abs_of_nonneg hdiff_nn]
                calc |Sp n| * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))
                    ≤ ((Csw + 40) * (n : ℝ) / Dden) *
                        ((8 / δ) ^ 2 / ((n : ℝ) * (Real.log (X : ℝ)) ^ 2)) :=
                      mul_le_mul (hSp_le n (by omega) hnT.le) (hdiff_le.trans hdiff_X) hdiff_nn (by positivity)
                  _ = (Csw + 40) * (8 / δ) ^ (E + 3) / (Real.log (X : ℝ)) ^ (E + 3) := by
                      dsimp only [Dden]
                      rw [Real.mul_rpow (by positivity) hlogX_pos.le]
                      have hinv : ((δ / 8) ^ (E + 1))⁻¹ = (8 / δ) ^ (E + 1) := by
                        rw [← Real.inv_rpow (by positivity), inv_div]
                      have hp1 : (8 / δ) ^ (E + 1) * (8 / δ) ^ 2 = (8 / δ) ^ (E + 3) := by
                        rw [← Real.rpow_natCast (8 / δ) 2, ← Real.rpow_add (by positivity)]; congr 1; push_cast; ring
                      have hp2 : (Real.log (X : ℝ)) ^ (E + 1) * (Real.log (X : ℝ)) ^ 2 = (Real.log (X : ℝ)) ^ (E + 3) := by
                        rw [← Real.rpow_natCast (Real.log (X : ℝ)) 2, ← Real.rpow_add hlogX_pos]; congr 1; push_cast; ring
                      rw [div_mul_div_comm, ← hp2]
                      have h1 : ((Csw + 40) * (n : ℝ) * (8 / δ) ^ 2) /
                          (((δ / 8) ^ (E + 1) * (Real.log (X : ℝ)) ^ (E + 1)) * ((n : ℝ) * (Real.log (X : ℝ)) ^ 2)) =
                          (Csw + 40) * (((δ / 8) ^ (E + 1))⁻¹ * (8 / δ) ^ 2) /
                          ((Real.log (X : ℝ)) ^ (E + 1) * (Real.log (X : ℝ)) ^ 2) := by
                        field_simp [hn_pos.ne', hlogX_pos.ne',
                          (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < δ / 8) (E + 1)).ne']
                      rw [h1, hinv, hp1]
            _ = ((Finset.Ico (M + 1) T).card : ℝ) *
                  ((Csw + 40) * (8 / δ) ^ (E + 3) / (Real.log (X : ℝ)) ^ (E + 3)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (T : ℝ) * ((Csw + 40) * (8 / δ) ^ (E + 3) / (Real.log (X : ℝ)) ^ (E + 3)) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                rw [Nat.card_Ico]; exact_mod_cast (by omega : T - (M + 1) ≤ T)
            _ = (Csw + 40) * (8 / δ) ^ (E + 3) * (T : ℝ) / (Real.log (X : ℝ)) ^ (E + 3) := by ring
        have h8δ_ge1 : (1 : ℝ) ≤ 8 / δ := by
          rw [le_div_iff₀ hδ]; linarith only [hδ1]
        have hpow_8δ : (8 / δ) ^ (E + 2) ≤ (8 / δ) ^ (E + 3) :=
          Real.rpow_le_rpow_of_exponent_le h8δ_ge1 (by linarith)
        have hlogX_ge1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by linarith only [hlogX_ge4]
        have hpow_log2 : (Real.log (X : ℝ)) ^ E ≤ (Real.log (X : ℝ)) ^ (E + 2) :=
          Real.rpow_le_rpow_of_exponent_le hlogX_ge1 (by linarith)
        have hpow_log3 : (Real.log (X : ℝ)) ^ E ≤ (Real.log (X : ℝ)) ^ (E + 3) :=
          Real.rpow_le_rpow_of_exponent_le hlogX_ge1 (by linarith)
        have hbd2 : (Csw + 40) * (8 / δ) ^ (E + 2) * (T : ℝ) / (Real.log (X : ℝ)) ^ (E + 2) ≤
            (Csw + 40) * (8 / δ) ^ (E + 3) * (T : ℝ) / (Real.log (X : ℝ)) ^ E := by
          calc (Csw + 40) * (8 / δ) ^ (E + 2) * (T : ℝ) / (Real.log (X : ℝ)) ^ (E + 2)
              ≤ (Csw + 40) * (8 / δ) ^ (E + 3) * (T : ℝ) / (Real.log (X : ℝ)) ^ (E + 2) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hpow_8δ (by positivity)) (Nat.cast_nonneg T)) (by positivity)
            _ ≤ (Csw + 40) * (8 / δ) ^ (E + 3) * (T : ℝ) / (Real.log (X : ℝ)) ^ E :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_log2
        have hbd3 : (Csw + 40) * (8 / δ) ^ (E + 3) * (T : ℝ) / (Real.log (X : ℝ)) ^ (E + 3) ≤
            (Csw + 40) * (8 / δ) ^ (E + 3) * (T : ℝ) / (Real.log (X : ℝ)) ^ E :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_log3
        have htri : |Sp T * (1 / Real.log (T : ℝ)) - Sp M * (1 / Real.log ((M + 1 : ℕ) : ℝ)) +
            ∑ n ∈ Finset.Ico (M + 1) T, Sp n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))| ≤
            |Sp T * (1 / Real.log (T : ℝ))| + |Sp M * (1 / Real.log ((M + 1 : ℕ) : ℝ))| +
            |∑ n ∈ Finset.Ico (M + 1) T, Sp n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))| := by
          calc |Sp T * (1 / Real.log (T : ℝ)) - Sp M * (1 / Real.log ((M + 1 : ℕ) : ℝ)) + _|
              ≤ |Sp T * (1 / Real.log (T : ℝ)) - Sp M * (1 / Real.log ((M + 1 : ℕ) : ℝ))| + |_| := abs_add_le _ _
            _ ≤ (|Sp T * (1 / Real.log (T : ℝ))| + |Sp M * (1 / Real.log ((M + 1 : ℕ) : ℝ))|) + |_| :=
                (add_le_add (abs_sub _ _) le_rfl)
        have hnn : 0 ≤ (Csw + 40) * (8 / δ) ^ (E + 3) * (T : ℝ) / (Real.log (X : ℝ)) ^ E := by positivity
        have h20 : 20 * ((Csw + 40) * (8 / δ) ^ (E + 3) * (T : ℝ) / (Real.log (X : ℝ)) ^ E) =
            20 * (Csw + 40) * (8 / δ) ^ (E + 3) * (T : ℝ) / (Real.log (X : ℝ)) ^ E := by ring
        linarith only [htri, hT_term, hM_term, hIco_term, hbd2, hbd3, hnn, h20]
      have hre := hcoord Complex.re Complex.add_re (fun s f => Complex.re_sum s f)
        (fun r z => by simp) Complex.abs_re_le_norm
      have him := hcoord Complex.im Complex.add_im (fun s f => Complex.im_sum s f)
        (fun r z => by simp) Complex.abs_im_le_norm
      have htail : ‖∑ p ∈ (gPrimaryPrimes T).filter (fun p => M < gnorm p), gCharEval χ p‖ ≤
          40 * (Csw + 40) * (8 / δ) ^ (E + 3) * (T : ℝ) / (Real.log (X : ℝ)) ^ E := by
        have h := Complex.norm_le_abs_re_add_abs_im
          (∑ p ∈ (gPrimaryPrimes T).filter (fun p => M < gnorm p), gCharEval χ p)
        have h40 : 20 * (Csw + 40) * (8 / δ) ^ (E + 3) * (T : ℝ) / (Real.log (X : ℝ)) ^ E +
            20 * (Csw + 40) * (8 / δ) ^ (E + 3) * (T : ℝ) / (Real.log (X : ℝ)) ^ E =
            40 * (Csw + 40) * (8 / δ) ^ (E + 3) * (T : ℝ) / (Real.log (X : ℝ)) ^ E := by ring
        linarith only [h, hre, him, h40]
      have hhead : ‖∑ p ∈ gPrimaryPrimes M, gCharEval χ p‖ ≤
          20 * (T : ℝ) / (Real.log (X : ℝ)) ^ E := by
        have htrivM : ‖∑ p ∈ gPrimaryPrimes M, gCharEval χ p‖ ≤ 20 * (M : ℝ) := by
          calc ‖∑ p ∈ gPrimaryPrimes M, gCharEval χ p‖
              ≤ ∑ p ∈ gPrimaryPrimes M, ‖gCharEval χ p‖ := norm_sum_le _ _
            _ ≤ ∑ _p ∈ gPrimaryPrimes M, (1 : ℝ) :=
                Finset.sum_le_sum fun p _ => norm_gCharEval_le_one (isPrimary_ne_zero hcp) χ p
            _ = ((gPrimaryPrimes M).card : ℝ) := by simp
            _ ≤ ((gPrimaryBall M).card : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
            _ ≤ 20 * (M : ℝ) := card_gPrimaryBall_le_twenty (by omega)
        have hsqrtT_ge : (Real.log (X : ℝ)) ^ E ≤ Real.sqrt (T : ℝ) := by
          have h1 : (Real.log (X : ℝ)) ^ E ≤ (Real.log (X : ℝ)) ^ (E + 3) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogX_ge4]) (by linarith)
          have h2 : (X : ℝ) ^ (δ / 16) ≤ Real.sqrt (T : ℝ) := by
            have h3 : (X : ℝ) ^ (δ / 16) ≤ (X : ℝ) ^ (δ / 4) :=
              Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hδ])
            have h4 : (X : ℝ) ^ (δ / 4) ≤ Real.sqrt (T : ℝ) := by
              have hsq : ((X : ℝ) ^ (δ / 4)) ^ 2 = (X : ℝ) ^ (δ / 2) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; congr 1; push_cast; ring
              have := hTsmall.le
              rw [← Real.sq_sqrt (Nat.cast_nonneg T)] at this
              nlinarith only [hsq, this, Real.rpow_nonneg hXpos.le (δ / 4), Real.sqrt_nonneg (T : ℝ)]
            exact h3.trans h4
          exact h1.trans (hlog_pow_le.trans h2)
        have hT_div : Real.sqrt (T : ℝ) ≤ (T : ℝ) / (Real.log (X : ℝ)) ^ E := by
          rw [le_div_iff₀ (by positivity)]
          calc Real.sqrt (T : ℝ) * (Real.log (X : ℝ)) ^ E
              ≤ Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) :=
                mul_le_mul_of_nonneg_left hsqrtT_ge (Real.sqrt_nonneg _)
            _ = (T : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg T)
        have h20 : 20 * ((T : ℝ) / (Real.log (X : ℝ)) ^ E) = 20 * (T : ℝ) / (Real.log (X : ℝ)) ^ E := by ring
        linarith only [htrivM, hM_real_le, hT_div, h20]
      rw [hsplit]
      have htot_C : 40 * (Csw + 40) * (8 / δ) ^ (E + 3) + 20 ≤ max Cbig Csmall := by
        have h1 : 1000 * (Csw + 40) * ((8 / δ) ^ (E + 3) + 1) ≤ Cbig := le_max_right _ _
        have h2 : Cbig ≤ max Cbig Csmall := le_max_left _ _
        have h3 : 0 ≤ (Csw + 40) * (8 / δ) ^ (E + 3) := by positivity
        nlinarith only [h1, h2, h3, hCsw]
      have hC_nn : 0 ≤ max Cbig Csmall := by linarith only [hC_ge40]
      calc ‖(∑ p ∈ gPrimaryPrimes M, gCharEval χ p) +
            ∑ p ∈ (gPrimaryPrimes T).filter (fun p => M < gnorm p), gCharEval χ p‖
          ≤ ‖∑ p ∈ gPrimaryPrimes M, gCharEval χ p‖ +
            ‖∑ p ∈ (gPrimaryPrimes T).filter (fun p => M < gnorm p), gCharEval χ p‖ := norm_add_le _ _
        _ ≤ 20 * (T : ℝ) / (Real.log (X : ℝ)) ^ E +
            40 * (Csw + 40) * (8 / δ) ^ (E + 3) * (T : ℝ) / (Real.log (X : ℝ)) ^ E :=
            (add_le_add hhead htail)
        _ = (40 * (Csw + 40) * (8 / δ) ^ (E + 3) + 20) * (T : ℝ) / (Real.log (X : ℝ)) ^ E := by ring
        _ ≤ max Cbig Csmall * (T : ℝ) / (Real.log (X : ℝ)) ^ E :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right htot_C (Nat.cast_nonneg T)) (by positivity)
        _ ≤ max Cbig Csmall * (T : ℝ) / (Real.log (X : ℝ)) ^ E +
            max Cbig Csmall * (X : ℝ) ^ (δ / 2) * (Real.log (X : ℝ) + 1) := by
            have : 0 ≤ max Cbig Csmall * (X : ℝ) ^ (δ / 2) * (Real.log (X : ℝ) + 1) := by positivity
            linarith only [this]

/-! ### Section 4: Gaussian Bombieri–Vinogradov for `gLambda`, `gTheta`, and `gPi` -/

/-- Weighted von Mangoldt congruence sum over `z = u * w` (`u ∈ gUnits`, `w ∈ gPrimaryBall X`) with `d ∣ a - z`. -/
def gPsiCong (X : ℕ) (d a : GaussianInt) : ℝ :=
  ∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall X).filter (fun z => d ∣ a - u * z), gLambda z

/-- Log-weighted prime congruence sum over `gPrimeBall X` with `d ∣ a - p`. -/
def gThetaCong (X : ℕ) (d a : GaussianInt) : ℝ :=
  ∑ p ∈ (gPrimeBall X).filter (fun p => d ∣ a - p), Real.log (gnorm p : ℝ)

/-- Unweighted prime count in `gPrimeBall X` with `d ∣ a - p`. -/
def gPiCong (X : ℕ) (d a : GaussianInt) : ℕ :=
  ((gPrimeBall X).filter (fun p => d ∣ a - p)).card

/-- Rewrite `gThetaCong` via units and primary primes. -/
lemma gThetaCong_eq_units_primary (X : ℕ) (d a : GaussianInt) :
    gThetaCong X d a =
      ∑ u ∈ gUnits, ∑ p ∈ (gPrimaryPrimes X).filter (fun p => d ∣ a - u * p), Real.log (gnorm p : ℝ) := by
  unfold gThetaCong
  have h1 : ∑ p ∈ (gPrimeBall X).filter (fun p => d ∣ a - p), Real.log (gnorm p : ℝ) =
      ∑ p ∈ gPrimeBall X, if d ∣ a - p then Real.log (gnorm p : ℝ) else 0 := by
    rw [Finset.sum_filter]
  rw [h1, sum_gPrimeBall_eq_sum_units_primary]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hu' : IsUnit u := (mem_gUnits_iff u).1 hu
  rw [gnorm_mul, gnorm_unit hu', one_mul]

/-- Rewrite `gPiCong` via units and primary primes. -/
lemma gPiCong_eq_units_primary (X : ℕ) (d a : GaussianInt) :
    (gPiCong X d a : ℝ) =
      ∑ u ∈ gUnits, (((gPrimaryPrimes X).filter (fun p => d ∣ a - u * p)).card : ℝ) := by
  unfold gPiCong
  have h1 : (((gPrimeBall X).filter (fun p => d ∣ a - p)).card : ℝ) =
      ∑ p ∈ gPrimeBall X, if d ∣ a - p then (1 : ℝ) else 0 := by
    simp [Finset.sum_boole]
  rw [h1, sum_gPrimeBall_eq_sum_units_primary]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp [Finset.sum_boole]

/-- Auxiliary bijection identifying Vaughan Type II sum with the real part of `gBilinearCongSum`. -/
private lemma vaughan_S3_eq_bilinearCong {X U V : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V)
    (d a : GaussianInt) :
    (∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall X).filter (fun z => U < gnorm z ∧ d ∣ a - u * z),
        ∑ m ∈ (gDivisors z).filter (fun m => U < gnorm m ∧ V < gnorm (primary (z / m))),
          vaughanA U m * gLambda (primary (z / m))) =
      (gBilinearCongSum X (X / V) (X / U)
        (fun m => if U < gnorm m then (vaughanA U m : ℂ) else 0)
        (fun k => if V < gnorm k then (gLambda k : ℂ) else 0) d a).re := by
  unfold gBilinearCongSum
  rw [Complex.re_sum]
  have hR : ∑ u ∈ gUnits, (∑ m ∈ gPrimaryBall (X / V),
      ∑ k ∈ (gPrimaryBall (X / U)).filter (fun k => gnorm m * gnorm k ≤ X ∧ gModMk d (u * m * k) = gModMk d a),
        (if U < gnorm m then (vaughanA U m : ℂ) else 0) *
        (if V < gnorm k then (gLambda k : ℂ) else 0)).re =
      ∑ s ∈ ((gUnits ×ˢ gPrimaryBall (X / V)) ×ˢ gPrimaryBall (X / U)).filter
        (fun s => U < gnorm s.1.2 ∧ V < gnorm s.2 ∧ gnorm s.1.2 * gnorm s.2 ≤ X ∧ d ∣ a - s.1.1 * s.1.2 * s.2),
        vaughanA U s.1.2 * gLambda s.2 := by
    have hre : ∀ u ∈ gUnits,
        (∑ m ∈ gPrimaryBall (X / V),
          ∑ k ∈ (gPrimaryBall (X / U)).filter (fun k => gnorm m * gnorm k ≤ X ∧ gModMk d (u * m * k) = gModMk d a),
            (if U < gnorm m then (vaughanA U m : ℂ) else 0) *
            (if V < gnorm k then (gLambda k : ℂ) else 0)).re =
        ∑ m ∈ gPrimaryBall (X / V), ∑ k ∈ gPrimaryBall (X / U),
          if U < gnorm m ∧ V < gnorm k ∧ gnorm m * gnorm k ≤ X ∧ d ∣ a - u * m * k then
            vaughanA U m * gLambda k else 0 := by
      intro u _
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Complex.re_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hmod : gModMk d (u * m * k) = gModMk d a ↔ d ∣ a - u * m * k := by
        rw [gModMk_eq_iff, dvd_sub_comm]
      simp only [hmod]
      by_cases hmU : U < gnorm m <;> by_cases hkV : V < gnorm k <;>
        by_cases hmk : gnorm m * gnorm k ≤ X <;> by_cases hdvd : d ∣ a - u * m * k <;>
        simp [hmU, hkV, hmk, hdvd]
    rw [Finset.sum_congr rfl hre, ← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_filter]
  rw [hR]
  have hL : ∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall X).filter (fun z => U < gnorm z ∧ d ∣ a - u * z),
      ∑ m ∈ (gDivisors z).filter (fun m => U < gnorm m ∧ V < gnorm (primary (z / m))),
        vaughanA U m * gLambda (primary (z / m)) =
      ∑ t ∈ ((gUnits ×ˢ gPrimaryBall X).filter (fun p => U < gnorm p.2 ∧ d ∣ a - p.1 * p.2)).sigma
        (fun p => (gDivisors p.2).filter (fun m => U < gnorm m ∧ V < gnorm (primary (p.2 / m)))),
        vaughanA U t.2 * gLambda (primary (t.1.2 / t.2)) := by
    rw [Finset.sum_sigma, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ => by rw [Finset.sum_filter]
  rw [hL]
  refine Finset.sum_bij
    (fun t _ => ((t.1.1 * (primaryUnit_isUnit (t.2 * primary (t.1.2 / t.2))).unit.val, t.2),
      primary (t.1.2 / t.2))) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro t ht
    rcases Finset.mem_sigma.1 ht with ⟨hp, hm⟩
    rcases Finset.mem_filter.1 hp with ⟨hprod, _, hdvd⟩
    rcases Finset.mem_product.1 hprod with ⟨hu, hz⟩
    rcases mem_gPrimaryBall.1 hz with ⟨hzp, hzX⟩
    rcases Finset.mem_filter.1 hm with ⟨hmd, hmU, hkV⟩
    have hmp := (mem_gDivisors.1 hmd).2.1
    have hkp := (mem_gDivisors.1 (cofactor_mem_gDivisors hmd)).2.1
    have hu_unit := (mem_gUnits_iff t.1.1).1 hu
    let k := primary (t.1.2 / t.2)
    have hmk : primary (t.2 * k) = t.1.2 := by rw [primary_mul_cofactor hmd, primary_eq_self hzp]
    have hmk_eq : (primaryUnit_isUnit (t.2 * k)).unit.val * (t.2 * k) = t.1.2 := by simpa [primary] using hmk
    have hu'_unit := hu_unit.mul (primaryUnit_isUnit (t.2 * k)).unit.isUnit
    have hprod_eq : (t.1.1 * (primaryUnit_isUnit (t.2 * k)).unit.val) * t.2 * k = t.1.1 * t.1.2 := by
      rw [← hmk_eq]; ring
    have hgn : gnorm t.2 * gnorm k ≤ X := by rw [← gnorm_eq_mul_cofactor hmd]; exact hzX
    have hm_le : gnorm t.2 ≤ X / V := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < V)]
      exact (Nat.mul_le_mul_left _ (le_of_lt hkV)).trans hgn
    have hk_le : gnorm k ≤ X / U := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < U), mul_comm]
      exact (Nat.mul_le_mul_right _ (le_of_lt hmU)).trans hgn
    exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_product.2
      ⟨(mem_gUnits_iff _).2 hu'_unit, mem_gPrimaryBall.2 ⟨hmp, hm_le⟩⟩,
      mem_gPrimaryBall.2 ⟨hkp, hk_le⟩⟩, hmU, hkV, hgn, by rw [hprod_eq]; exact hdvd⟩
  · intro t1 ht1 t2 ht2 heq
    have hm_eq : t1.2 = t2.2 := congrArg (fun x => x.1.2) heq
    have hk_eq : primary (t1.1.2 / t1.2) = primary (t2.1.2 / t2.2) := congrArg Prod.snd heq
    have hu_eq : t1.1.1 * (primaryUnit_isUnit (t1.2 * primary (t1.1.2 / t1.2))).unit.val =
        t2.1.1 * (primaryUnit_isUnit (t2.2 * primary (t2.1.2 / t2.2))).unit.val :=
      congrArg (fun x => x.1.1) heq
    rcases Finset.mem_sigma.1 ht1 with ⟨hp1, hm1⟩
    rcases Finset.mem_sigma.1 ht2 with ⟨hp2, hm2⟩
    have hz1p := (mem_gPrimaryBall.1 (Finset.mem_product.1 (Finset.mem_filter.1 hp1).1).2).1
    have hz2p := (mem_gPrimaryBall.1 (Finset.mem_product.1 (Finset.mem_filter.1 hp2).1).2).1
    have hz_eq : t1.1.2 = t2.1.2 := by
      have h1 := primary_mul_cofactor (Finset.mem_filter.1 hm1).1
      have h2 := primary_mul_cofactor (Finset.mem_filter.1 hm2).1
      rw [primary_eq_self hz1p] at h1; rw [primary_eq_self hz2p] at h2
      rw [← h1, ← h2, hk_eq, hm_eq]
    have hu1_eq : t1.1.1 = t2.1.1 := by
      rw [hk_eq, hm_eq] at hu_eq
      exact mul_right_cancel₀ (primaryUnit_isUnit _).unit.ne_zero hu_eq
    rcases t1 with ⟨⟨u1, z1⟩, m1⟩
    rcases t2 with ⟨⟨u2, z2⟩, m2⟩
    simp only at hm_eq hz_eq hu1_eq; subst hm_eq; subst hz_eq; subst hu1_eq; rfl
  · intro s hs
    rcases Finset.mem_filter.1 hs with ⟨hprod, hmU, hkV, hmkX, hdvd⟩
    rcases Finset.mem_product.1 hprod with ⟨hpr1, hkb⟩
    rcases Finset.mem_product.1 hpr1 with ⟨hu, hmb⟩
    rcases mem_gPrimaryBall.1 hmb with ⟨hmp, _⟩
    rcases mem_gPrimaryBall.1 hkb with ⟨hkp, _⟩
    have hu_unit := (mem_gUnits_iff s.1.1).1 hu
    have hm0 := isPrimary_ne_zero hmp
    have hk0 := isPrimary_ne_zero hkp
    let z := primary (s.1.2 * s.2)
    have hzp : IsPrimary z := isPrimary_primary (mul_ne_zero hm0 hk0)
    have hz0 := isPrimary_ne_zero hzp
    have hzX : gnorm z ≤ X := by rw [gnorm_primary, gnorm_mul]; exact hmkX
    have hzU : U < gnorm z := by
      rw [gnorm_primary, gnorm_mul]
      have hk1 : 1 ≤ gnorm s.2 := (gnorm_pos_iff s.2).2 hk0
      nlinarith only [hmU, hk1]
    have hmd : s.1.2 ∈ gDivisors z :=
      mem_gDivisors.2 ⟨hz0, hmp, by rw [(primary_associated _).dvd_iff_dvd_right]; exact dvd_mul_right _ _⟩
    have hcof : primary (z / s.1.2) = s.2 := by
      have h1 := primary_mul_cofactor hmd
      rw [primary_eq_self hzp] at h1
      exact primary_unique (mem_gDivisors.1 (cofactor_mem_gDivisors hmd)).2.1 hkp
        (assoc_cancel_left hm0 (associated_iff_primary_eq.2 h1))
    let u0 := s.1.1 * (primaryUnit_isUnit (s.1.2 * s.2)).unit⁻¹.val
    have hu0_unit := hu_unit.mul (primaryUnit_isUnit (s.1.2 * s.2)).unit⁻¹.isUnit
    have huz : u0 * z = s.1.1 * s.1.2 * s.2 := by
      dsimp only [u0, z, primary]
      have hinv := primaryUnit_inv_mul (s.1.2 * s.2)
      calc s.1.1 * (primaryUnit_isUnit (s.1.2 * s.2)).unit⁻¹.val *
            (primaryUnit (s.1.2 * s.2) * (s.1.2 * s.2))
          = s.1.1 * ((primaryUnit_isUnit (s.1.2 * s.2)).unit⁻¹.val *
              primaryUnit (s.1.2 * s.2)) * (s.1.2 * s.2) := by ring
        _ = s.1.1 * 1 * (s.1.2 * s.2) := by rw [hinv]
        _ = s.1.1 * s.1.2 * s.2 := by ring
    refine ⟨⟨(u0, z), s.1.2⟩, Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_product.2
      ⟨(mem_gUnits_iff u0).2 hu0_unit, mem_gPrimaryBall.2 ⟨hzp, hzX⟩⟩, hzU, by rw [huz]; exact hdvd⟩,
      Finset.mem_filter.2 ⟨hmd, hmU, by rw [hcof]; exact hkV⟩⟩, ?_⟩
    rcases s with ⟨⟨u, m⟩, k⟩
    refine Prod.ext (Prod.ext ?_ rfl) hcof
    rw [hcof]
    dsimp only [u0]
    rw [mul_assoc, primaryUnit_inv_mul_unit (m * k), mul_one]

/-- Auxiliary bijection identifying Vaughan Type II main term with the real part of `gBilinearMainSum`. -/
private lemma vaughan_S3_eq_bilinearMain {X U V : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V) (d : GaussianInt) :
    (4 / (gPhi d : ℝ)) * (∑ z ∈ (gPrimaryBall X).filter (fun z => U < gnorm z ∧ IsCoprime z d),
        ∑ m ∈ (gDivisors z).filter (fun m => U < gnorm m ∧ V < gnorm (primary (z / m))),
          vaughanA U m * gLambda (primary (z / m))) =
      (gBilinearMainSum X (X / V) (X / U)
        (fun m => if U < gnorm m then (vaughanA U m : ℂ) else 0)
        (fun k => if V < gnorm k then (gLambda k : ℂ) else 0) d).re := by
  unfold gBilinearMainSum
  have hcast : (4 / (gPhi d : ℂ)) = ((4 / (gPhi d : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.re_ofReal_mul]
  congr 1
  have hR : (∑ m ∈ gPrimaryBall (X / V),
      ∑ k ∈ (gPrimaryBall (X / U)).filter (fun k => gnorm m * gnorm k ≤ X ∧ IsCoprime (m * k) d),
        (if U < gnorm m then (vaughanA U m : ℂ) else 0) *
        (if V < gnorm k then (gLambda k : ℂ) else 0)).re =
      ∑ s ∈ (gPrimaryBall (X / V) ×ˢ gPrimaryBall (X / U)).filter
        (fun s => U < gnorm s.1 ∧ V < gnorm s.2 ∧ gnorm s.1 * gnorm s.2 ≤ X ∧ IsCoprime (s.1 * s.2) d),
        vaughanA U s.1 * gLambda s.2 := by
    rw [Complex.re_sum]
    have hinner : ∀ m ∈ gPrimaryBall (X / V),
        (∑ k ∈ (gPrimaryBall (X / U)).filter (fun k => gnorm m * gnorm k ≤ X ∧ IsCoprime (m * k) d),
          (if U < gnorm m then (vaughanA U m : ℂ) else 0) *
          (if V < gnorm k then (gLambda k : ℂ) else 0)).re =
        ∑ k ∈ gPrimaryBall (X / U),
          if U < gnorm m ∧ V < gnorm k ∧ gnorm m * gnorm k ≤ X ∧ IsCoprime (m * k) d then
            vaughanA U m * gLambda k else 0 := by
      intro m _
      rw [Complex.re_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h1 : U < gnorm m <;> by_cases h2 : V < gnorm k <;>
        by_cases h3 : gnorm m * gnorm k ≤ X <;> by_cases h4 : IsCoprime (m * k) d <;>
        simp [h1, h2, h3, h4]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_product', ← Finset.sum_filter]
  rw [hR]
  have hL : ∑ z ∈ (gPrimaryBall X).filter (fun z => U < gnorm z ∧ IsCoprime z d),
      ∑ m ∈ (gDivisors z).filter (fun m => U < gnorm m ∧ V < gnorm (primary (z / m))),
        vaughanA U m * gLambda (primary (z / m)) =
      ∑ t ∈ ((gPrimaryBall X).filter (fun z => U < gnorm z ∧ IsCoprime z d)).sigma
        (fun z => (gDivisors z).filter (fun m => U < gnorm m ∧ V < gnorm (primary (z / m)))),
        vaughanA U t.2 * gLambda (primary (t.1 / t.2)) := by rw [Finset.sum_sigma]
  rw [hL]
  refine Finset.sum_bij (fun t _ => (t.2, primary (t.1 / t.2))) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro t ht
    rcases Finset.mem_sigma.1 ht with ⟨hzf, hmf⟩
    rcases Finset.mem_filter.1 hzf with ⟨hzb, _, hzc⟩
    rcases mem_gPrimaryBall.1 hzb with ⟨hzp, hzX⟩
    rcases Finset.mem_filter.1 hmf with ⟨hmd, hmU, hkV⟩
    have hmp := (mem_gDivisors.1 hmd).2.1
    have hkp := (mem_gDivisors.1 (cofactor_mem_gDivisors hmd)).2.1
    let k := primary (t.1 / t.2)
    have hgn : gnorm t.2 * gnorm k ≤ X := by rw [← gnorm_eq_mul_cofactor hmd]; exact hzX
    have hm_le : gnorm t.2 ≤ X / V := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < V)]
      exact (Nat.mul_le_mul_left _ (le_of_lt hkV)).trans hgn
    have hk_le : gnorm k ≤ X / U := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < U), mul_comm]
      exact (Nat.mul_le_mul_right _ (le_of_lt hmU)).trans hgn
    have hcop : IsCoprime (t.2 * k) d := by
      have hmk : primary (t.2 * k) = t.1 := by rw [primary_mul_cofactor hmd, primary_eq_self hzp]
      rw [← hmk] at hzc
      dsimp only [primary] at hzc
      exact (isCoprime_unit_mul_left_iff (primaryUnit_isUnit _)).1 hzc
    exact Finset.mem_filter.2 ⟨Finset.mem_product.2
      ⟨mem_gPrimaryBall.2 ⟨hmp, hm_le⟩, mem_gPrimaryBall.2 ⟨hkp, hk_le⟩⟩, hmU, hkV, hgn, hcop⟩
  · intro t1 ht1 t2 ht2 heq
    have hm_eq : t1.2 = t2.2 := congrArg Prod.fst heq
    have hk_eq : primary (t1.1 / t1.2) = primary (t2.1 / t2.2) := congrArg Prod.snd heq
    rcases Finset.mem_sigma.1 ht1 with ⟨hz1, hm1⟩
    rcases Finset.mem_sigma.1 ht2 with ⟨hz2, hm2⟩
    have hz1p := (mem_gPrimaryBall.1 (Finset.mem_filter.1 hz1).1).1
    have hz2p := (mem_gPrimaryBall.1 (Finset.mem_filter.1 hz2).1).1
    have hz_eq : t1.1 = t2.1 := by
      have h1 := primary_mul_cofactor (Finset.mem_filter.1 hm1).1
      have h2 := primary_mul_cofactor (Finset.mem_filter.1 hm2).1
      rw [primary_eq_self hz1p] at h1; rw [primary_eq_self hz2p] at h2
      rw [← h1, ← h2, hk_eq, hm_eq]
    cases t1; cases t2; simp only at hm_eq hz_eq; subst hm_eq; subst hz_eq; rfl
  · intro s hs
    rcases Finset.mem_filter.1 hs with ⟨hprod, hmU, hkV, hmkX, hcop⟩
    rcases Finset.mem_product.1 hprod with ⟨hmb, hkb⟩
    rcases mem_gPrimaryBall.1 hmb with ⟨hmp, _⟩
    rcases mem_gPrimaryBall.1 hkb with ⟨hkp, _⟩
    have hm0 := isPrimary_ne_zero hmp
    have hk0 := isPrimary_ne_zero hkp
    let z := primary (s.1 * s.2)
    have hzp : IsPrimary z := isPrimary_primary (mul_ne_zero hm0 hk0)
    have hz0 := isPrimary_ne_zero hzp
    have hzX : gnorm z ≤ X := by rw [gnorm_primary, gnorm_mul]; exact hmkX
    have hzU : U < gnorm z := by
      rw [gnorm_primary, gnorm_mul]
      have hk1 : 1 ≤ gnorm s.2 := (gnorm_pos_iff s.2).2 hk0
      nlinarith only [hmU, hk1]
    have hzc : IsCoprime z d := by
      dsimp only [z, primary]
      exact (isCoprime_unit_mul_left_iff (primaryUnit_isUnit _)).2 hcop
    have hmd : s.1 ∈ gDivisors z :=
      mem_gDivisors.2 ⟨hz0, hmp, by rw [(primary_associated _).dvd_iff_dvd_right]; exact dvd_mul_right _ _⟩
    have hcof : primary (z / s.1) = s.2 := by
      have h1 := primary_mul_cofactor hmd
      rw [primary_eq_self hzp] at h1
      exact primary_unique (mem_gDivisors.1 (cofactor_mem_gDivisors hmd)).2.1 hkp
        (assoc_cancel_left hm0 (associated_iff_primary_eq.2 h1))
    refine ⟨⟨z, s.1⟩, Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨mem_gPrimaryBall.2 ⟨hzp, hzX⟩, hzU, hzc⟩,
      Finset.mem_filter.2 ⟨hmd, hmU, by rw [hcof]; exact hkV⟩⟩, ?_⟩
    cases s; exact Prod.ext rfl hcof

/-- Pointwise per-modulus Vaughan triangle inequality separating Type I and Type II errors. -/
private lemma vaughan_per_d_triangle {X U : ℕ} (hU : 1 ≤ U) (hUX : U ≤ X) (d a : GaussianInt) :
    |gPsiCong X d a - 4 * (X : ℝ) / (gPhi d : ℝ)| ≤
      |(4 / (gPhi d : ℝ)) * (∑ z ∈ (gPrimaryBall X).filter (fun z => IsCoprime z d), gLambda z) -
        4 * (X : ℝ) / (gPhi d : ℝ)| +
      |(∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall U).filter (fun z => d ∣ a - u * z), gLambda z) -
        (4 / (gPhi d : ℝ)) * ∑ z ∈ (gPrimaryBall U).filter (fun z => IsCoprime z d), gLambda z| +
      |(∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall U).filter (fun z => d ∣ a - u * z),
          ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U),
            (gMu m : ℝ) * Real.log (gnorm (primary (z / m)) : ℝ)) -
        (4 / (gPhi d : ℝ)) * ∑ z ∈ (gPrimaryBall U).filter (fun z => IsCoprime z d),
          ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U),
            (gMu m : ℝ) * Real.log (gnorm (primary (z / m)) : ℝ)| +
      |(∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall U).filter (fun z => d ∣ a - u * z),
          ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U * U), vaughanC U U m) -
        (4 / (gPhi d : ℝ)) * ∑ z ∈ (gPrimaryBall U).filter (fun z => IsCoprime z d),
          ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U * U), vaughanC U U m| +
      |(∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall X).filter (fun z => d ∣ a - u * z),
          ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U),
            (gMu m : ℝ) * Real.log (gnorm (primary (z / m)) : ℝ)) -
        (4 / (gPhi d : ℝ)) * ∑ z ∈ (gPrimaryBall X).filter (fun z => IsCoprime z d),
          ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U),
            (gMu m : ℝ) * Real.log (gnorm (primary (z / m)) : ℝ)| +
      |(∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall X).filter (fun z => d ∣ a - u * z),
          ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U * U), vaughanC U U m) -
        (4 / (gPhi d : ℝ)) * ∑ z ∈ (gPrimaryBall X).filter (fun z => IsCoprime z d),
          ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U * U), vaughanC U U m| +
      ‖gBilinearCongSum X (X / U) (X / U)
          (fun m => if U < gnorm m then (vaughanA U m : ℂ) else 0)
          (fun k => if U < gnorm k then (gLambda k : ℂ) else 0) d a -
        gBilinearMainSum X (X / U) (X / U)
          (fun m => if U < gnorm m then (vaughanA U m : ℂ) else 0)
          (fun k => if U < gnorm k then (gLambda k : ℂ) else 0) d‖ := by
  let S1 : GaussianInt → ℝ := fun z =>
    ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U), (gMu m : ℝ) * Real.log (gnorm (primary (z / m)) : ℝ)
  let S2 : GaussianInt → ℝ := fun z =>
    ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U * U), vaughanC U U m
  have hsplit_F : ∀ F : GaussianInt → ℝ,
      ((∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall X).filter (fun z => d ∣ a - u * z), F z) -
        (4 / (gPhi d : ℝ)) * ∑ z ∈ (gPrimaryBall X).filter (fun z => IsCoprime z d), F z) =
      ((∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall U).filter (fun z => d ∣ a - u * z), F z) -
        (4 / (gPhi d : ℝ)) * ∑ z ∈ (gPrimaryBall U).filter (fun z => IsCoprime z d), F z) +
      ((∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall X).filter (fun z => U < gnorm z ∧ d ∣ a - u * z), F z) -
        (4 / (gPhi d : ℝ)) * ∑ z ∈ (gPrimaryBall X).filter (fun z => U < gnorm z ∧ IsCoprime z d), F z) := by
    intro F
    have hsub : gPrimaryBall U ⊆ gPrimaryBall X := fun z hz =>
      mem_gPrimaryBall.2 ⟨(mem_gPrimaryBall.1 hz).1, le_trans (mem_gPrimaryBall.1 hz).2 hUX⟩
    have h1 : ∀ u : GaussianInt,
        ∑ z ∈ (gPrimaryBall X).filter (fun z => d ∣ a - u * z), F z =
        (∑ z ∈ (gPrimaryBall U).filter (fun z => d ∣ a - u * z), F z) +
        ∑ z ∈ (gPrimaryBall X).filter (fun z => U < gnorm z ∧ d ∣ a - u * z), F z := by
      intro u
      have hsub' : (gPrimaryBall U).filter (fun z => d ∣ a - u * z) ⊆
          (gPrimaryBall X).filter (fun z => d ∣ a - u * z) := fun z hz =>
        Finset.mem_filter.2 ⟨hsub (Finset.mem_filter.1 hz).1, (Finset.mem_filter.1 hz).2⟩
      rw [← Finset.sum_sdiff hsub', add_comm]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext z; simp only [Finset.mem_sdiff, Finset.mem_filter, mem_gPrimaryBall]
      constructor
      · rintro ⟨⟨⟨hzp, hzX⟩, hdvd⟩, hnot⟩
        exact ⟨⟨hzp, hzX⟩, by by_contra hle; exact hnot ⟨⟨hzp, by omega⟩, hdvd⟩, hdvd⟩
      · rintro ⟨⟨hzp, hzX⟩, hgt, hdvd⟩
        exact ⟨⟨⟨hzp, hzX⟩, hdvd⟩, fun h => by omega⟩
    have h2 : ∑ z ∈ (gPrimaryBall X).filter (fun z => IsCoprime z d), F z =
        (∑ z ∈ (gPrimaryBall U).filter (fun z => IsCoprime z d), F z) +
        ∑ z ∈ (gPrimaryBall X).filter (fun z => U < gnorm z ∧ IsCoprime z d), F z := by
      have hsub' : (gPrimaryBall U).filter (fun z => IsCoprime z d) ⊆
          (gPrimaryBall X).filter (fun z => IsCoprime z d) := fun z hz =>
        Finset.mem_filter.2 ⟨hsub (Finset.mem_filter.1 hz).1, (Finset.mem_filter.1 hz).2⟩
      rw [← Finset.sum_sdiff hsub', add_comm]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext z; simp only [Finset.mem_sdiff, Finset.mem_filter, mem_gPrimaryBall]
      constructor
      · rintro ⟨⟨⟨hzp, hzX⟩, hcop⟩, hnot⟩
        exact ⟨⟨hzp, hzX⟩, by by_contra hle; exact hnot ⟨⟨hzp, by omega⟩, hcop⟩, hcop⟩
      · rintro ⟨⟨hzp, hzX⟩, hgt, hcop⟩
        exact ⟨⟨⟨hzp, hzX⟩, hcop⟩, fun h => by omega⟩
    rw [Finset.sum_congr rfl fun u _ => h1 u, Finset.sum_add_distrib, h2]
    ring
  have hv_cong : ∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall X).filter (fun z => U < gnorm z ∧ d ∣ a - u * z), gLambda z =
      (∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall X).filter (fun z => U < gnorm z ∧ d ∣ a - u * z), S1 z) -
      (∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall X).filter (fun z => U < gnorm z ∧ d ∣ a - u * z), S2 z) -
      (gBilinearCongSum X (X / U) (X / U)
        (fun m => if U < gnorm m then (vaughanA U m : ℂ) else 0)
        (fun k => if U < gnorm k then (gLambda k : ℂ) else 0) d a).re := by
    rw [← vaughan_S3_eq_bilinearCong hU hU d a, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z hz => ?_
    rcases Finset.mem_filter.1 hz with ⟨hzb, hzU, _⟩
    exact gaussian_vaughan_identity hU (mem_gPrimaryBall.1 hzb).1 hzU hzU
  have hv_main : (4 / (gPhi d : ℝ)) *
        ∑ z ∈ (gPrimaryBall X).filter (fun z => U < gnorm z ∧ IsCoprime z d), gLambda z =
      (4 / (gPhi d : ℝ)) * (∑ z ∈ (gPrimaryBall X).filter (fun z => U < gnorm z ∧ IsCoprime z d), S1 z) -
      (4 / (gPhi d : ℝ)) * (∑ z ∈ (gPrimaryBall X).filter (fun z => U < gnorm z ∧ IsCoprime z d), S2 z) -
      (gBilinearMainSum X (X / U) (X / U)
        (fun m => if U < gnorm m then (vaughanA U m : ℂ) else 0)
        (fun k => if U < gnorm k then (gLambda k : ℂ) else 0) d).re := by
    rw [← vaughan_S3_eq_bilinearMain hU hU d, ← mul_sub, ← mul_sub]
    congr 1
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z hz => ?_
    rcases Finset.mem_filter.1 hz with ⟨hzb, hzU, _⟩
    exact gaussian_vaughan_identity hU (mem_gPrimaryBall.1 hzb).1 hzU hzU
  have hsL := hsplit_F gLambda
  have hs1 := hsplit_F S1
  have hs2 := hsplit_F S2
  have hre_le : |(gBilinearCongSum X (X / U) (X / U)
        (fun m => if U < gnorm m then (vaughanA U m : ℂ) else 0)
        (fun k => if U < gnorm k then (gLambda k : ℂ) else 0) d a).re -
      (gBilinearMainSum X (X / U) (X / U)
        (fun m => if U < gnorm m then (vaughanA U m : ℂ) else 0)
        (fun k => if U < gnorm k then (gLambda k : ℂ) else 0) d).re| ≤
      ‖gBilinearCongSum X (X / U) (X / U)
          (fun m => if U < gnorm m then (vaughanA U m : ℂ) else 0)
          (fun k => if U < gnorm k then (gLambda k : ℂ) else 0) d a -
        gBilinearMainSum X (X / U) (X / U)
          (fun m => if U < gnorm m then (vaughanA U m : ℂ) else 0)
          (fun k => if U < gnorm k then (gLambda k : ℂ) else 0) d‖ := by
    rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
  have halg : gPsiCong X d a - 4 * (X : ℝ) / (gPhi d : ℝ) =
      ((4 / (gPhi d : ℝ)) * (∑ z ∈ (gPrimaryBall X).filter (fun z => IsCoprime z d), gLambda z) -
        4 * (X : ℝ) / (gPhi d : ℝ)) +
      ((∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall U).filter (fun z => d ∣ a - u * z), gLambda z) -
        (4 / (gPhi d : ℝ)) * ∑ z ∈ (gPrimaryBall U).filter (fun z => IsCoprime z d), gLambda z) -
      ((∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall U).filter (fun z => d ∣ a - u * z), S1 z) -
        (4 / (gPhi d : ℝ)) * ∑ z ∈ (gPrimaryBall U).filter (fun z => IsCoprime z d), S1 z) +
      ((∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall U).filter (fun z => d ∣ a - u * z), S2 z) -
        (4 / (gPhi d : ℝ)) * ∑ z ∈ (gPrimaryBall U).filter (fun z => IsCoprime z d), S2 z) +
      ((∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall X).filter (fun z => d ∣ a - u * z), S1 z) -
        (4 / (gPhi d : ℝ)) * ∑ z ∈ (gPrimaryBall X).filter (fun z => IsCoprime z d), S1 z) -
      ((∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall X).filter (fun z => d ∣ a - u * z), S2 z) -
        (4 / (gPhi d : ℝ)) * ∑ z ∈ (gPrimaryBall X).filter (fun z => IsCoprime z d), S2 z) -
      ((gBilinearCongSum X (X / U) (X / U)
          (fun m => if U < gnorm m then (vaughanA U m : ℂ) else 0)
          (fun k => if U < gnorm k then (gLambda k : ℂ) else 0) d a).re -
        (gBilinearMainSum X (X / U) (X / U)
          (fun m => if U < gnorm m then (vaughanA U m : ℂ) else 0)
          (fun k => if U < gnorm k then (gLambda k : ℂ) else 0) d).re) := by
    unfold gPsiCong; linarith only [hv_cong, hv_main, hsL, hs1, hs2]
  have h7 : ∀ x1 x2 x3 x4 x5 x6 x7 : ℝ,
      |x1 + x2 - x3 + x4 + x5 - x6 - x7| ≤ |x1| + |x2| + |x3| + |x4| + |x5| + |x6| + |x7| := by
    intro x1 x2 x3 x4 x5 x6 x7
    calc |x1 + x2 - x3 + x4 + x5 - x6 - x7|
        ≤ |x1 + x2 - x3 + x4 + x5 - x6| + |x7| := abs_sub _ _
      _ ≤ |x1 + x2 - x3 + x4 + x5| + |x6| + |x7| := by linarith only [abs_sub (x1 + x2 - x3 + x4 + x5) x6]
      _ ≤ |x1 + x2 - x3 + x4| + |x5| + |x6| + |x7| := by linarith only [abs_add_le (x1 + x2 - x3 + x4) x5]
      _ ≤ |x1 + x2 - x3| + |x4| + |x5| + |x6| + |x7| := by linarith only [abs_add_le (x1 + x2 - x3) x4]
      _ ≤ |x1 + x2| + |x3| + |x4| + |x5| + |x6| + |x7| := by linarith only [abs_sub (x1 + x2) x3]
      _ ≤ |x1| + |x2| + |x3| + |x4| + |x5| + |x6| + |x7| := by linarith only [abs_add_le x1 x2]
  rw [halg]
  exact (h7 _ _ _ _ _ _ _).trans (by linarith only [hre_le])

/-- Gaussian Bombieri–Vinogradov theorem for the von Mangoldt function `gLambda`. -/
theorem gaussian_bv_gLambda (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ Q : ℕ, 1 ≤ Q → Q ≤ X → (Q : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ (5 * A + 700) →
        ∀ a : GaussianInt,
          ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
            |gPsiCong X d a - 4 * (X : ℝ) / (gPhi d : ℝ)| ≤
            C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  obtain ⟨Csw, hCsw1, hsw⟩ := gaussian_sw_gLambda_uniform (10 * A + 1400) (5 * A + 700) (1 / 10)
    (by linarith only [hA]) (by linarith only [hA]) (by norm_num)
  obtain ⟨Cbil, hCbil, hbil⟩ := gaussian_bilinear_bv A (1 / 10) 1 4 (2 * Csw)
    hA (by norm_num) (by norm_num) le_rfl (by norm_num) (by linarith only [hCsw1])
  obtain ⟨Cpsi, hCpsi, hpsi⟩ := gPsi_error (A + 2) (by linarith only [hA])
  have hev1 := OAI.LargePrimeGaps.eventually_log_rpow_le_rpow (A + 10) (by norm_num : (0 : ℝ) < 1 / 40)
  have hev2 : ∀ᶠ x : ℝ in atTop, (1024 : ℝ) ≤ x := eventually_ge_atTop 1024
  have hev := hev1.and hev2
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X0, hX0⟩ := hev
  let N0 : ℕ := max 1024 ⌈X0⌉₊
  let Csmall : ℝ := 10000 * (N0 : ℝ) ^ 2 * (Real.log (N0 : ℝ) + 1) * (Real.log (N0 : ℝ)) ^ A + 1
  let Cbig : ℝ := Cbil + (10 : ℝ) ^ 12 * (Cpsi + 1)
  refine ⟨max Csmall Cbig, lt_of_lt_of_le (by dsimp only [Cbig]; positivity) (le_max_right _ _), ?_⟩
  intro X hX Q hQ hQX hQ_le a
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  by_cases hsmall : X ≤ N0
  · have hQ_leN : Q ≤ N0 := le_trans hQX hsmall
    have hlogX_leN : Real.log (X : ℝ) ≤ Real.log (N0 : ℝ) :=
      Real.log_le_log hXpos (by exact_mod_cast hsmall)
    have hper : ∀ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
        |gPsiCong X d a - 4 * (X : ℝ) / (gPhi d : ℝ)| ≤ 84 * (X : ℝ) * (Real.log (X : ℝ) + 1) := by
      intro d hd
      have hd0 := isPrimary_ne_zero (mem_gPrimaryBall.1 (Finset.mem_filter.1 hd).1).1
      have hphi1 : (1 : ℝ) ≤ (gPhi d : ℝ) := by exact_mod_cast gPhi_pos hd0
      have hpsi_le : gPsiCong X d a ≤ 80 * (X : ℝ) * (Real.log (X : ℝ) + 1) := by
        unfold gPsiCong
        calc ∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall X).filter (fun z => d ∣ a - u * z), gLambda z
            ≤ ∑ _u ∈ gUnits, ∑ z ∈ gPrimaryBall X, gLambda z :=
              Finset.sum_le_sum fun _ _ =>
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => gLambda_nonneg _
          _ = 4 * ∑ z ∈ gPrimaryBall X, gLambda z := by rw [Finset.sum_const, card_gUnits, nsmul_eq_mul]; norm_num
          _ ≤ 4 * (20 * (X : ℝ) * (Real.log (X : ℝ) + 1)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              calc ∑ z ∈ gPrimaryBall X, gLambda z
                  ≤ ∑ _z ∈ gPrimaryBall X, (Real.log (X : ℝ) + 1) :=
                    Finset.sum_le_sum fun z hz => by
                      rcases mem_gPrimaryBall.1 hz with ⟨hzp, hzX⟩
                      have hz0 := isPrimary_ne_zero hzp
                      have h1 := gLambda_le_log_gnorm hz0
                      have h2 : Real.log (gnorm z : ℝ) ≤ Real.log (X : ℝ) :=
                        Real.log_le_log (by exact_mod_cast (gnorm_pos_iff z).2 hz0) (by exact_mod_cast hzX)
                      linarith only [h1, h2]
                _ = ((gPrimaryBall X).card : ℝ) * (Real.log (X : ℝ) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ 20 * (X : ℝ) * (Real.log (X : ℝ) + 1) :=
                    mul_le_mul_of_nonneg_right (card_gPrimaryBall_le_twenty (by omega)) (by linarith only [hlogX_pos])
          _ = 80 * (X : ℝ) * (Real.log (X : ℝ) + 1) := by ring
      have hpsi_nn : 0 ≤ gPsiCong X d a :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => gLambda_nonneg _
      have hmain_le : 4 * (X : ℝ) / (gPhi d : ℝ) ≤ 4 * (X : ℝ) * (Real.log (X : ℝ) + 1) := by
        have h1 : 4 * (X : ℝ) / (gPhi d : ℝ) ≤ 4 * (X : ℝ) := div_le_self (by positivity) hphi1
        nlinarith only [h1, hXpos, hlogX_pos]
      rw [abs_le]
      constructor <;> linarith only [hpsi_nn, hpsi_le, hmain_le, (by positivity : 0 ≤ 4 * (X : ℝ) / (gPhi d : ℝ))]
    have hcardQ : (((gPrimaryBall Q).filter (fun d => IsCoprime a d)).card : ℝ) ≤ 20 * (N0 : ℝ) := by
      have h1 : ((gPrimaryBall Q).filter (fun d => IsCoprime a d)).card ≤ (gPrimaryBall Q).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      calc (((gPrimaryBall Q).filter (fun d => IsCoprime a d)).card : ℝ)
          ≤ ((gPrimaryBall Q).card : ℝ) := by exact_mod_cast h1
        _ ≤ 20 * (Q : ℝ) := card_gPrimaryBall_le_twenty hQ
        _ ≤ 20 * (N0 : ℝ) := by
            have hQle : (Q : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast hQ_leN
            linarith only [hQle]
    have hCs : Csmall ≤ max Csmall Cbig := le_max_left _ _
    calc ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
          |gPsiCong X d a - 4 * (X : ℝ) / (gPhi d : ℝ)|
        ≤ ∑ _d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
            84 * (X : ℝ) * (Real.log (X : ℝ) + 1) := Finset.sum_le_sum hper
      _ = (((gPrimaryBall Q).filter (fun d => IsCoprime a d)).card : ℝ) *
            (84 * (X : ℝ) * (Real.log (X : ℝ) + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (20 * (N0 : ℝ)) * (84 * (X : ℝ) * (Real.log (N0 : ℝ) + 1)) := by
          refine mul_le_mul hcardQ ?_ (by positivity) (by positivity)
          nlinarith only [hlogX_leN, hXpos]
      _ ≤ Csmall * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
          rw [le_div_iff₀ (by positivity)]
          have hpow : (Real.log (X : ℝ)) ^ A ≤ (Real.log (N0 : ℝ)) ^ A :=
            Real.rpow_le_rpow hlogX_pos.le hlogX_leN hA.le
          have hN01 : (1 : ℝ) ≤ (N0 : ℝ) := by
            have : 1 ≤ N0 := le_trans (by norm_num : 1 ≤ 1024) (le_max_left _ _)
            exact_mod_cast this
          have hlogN_nn : 0 ≤ Real.log (N0 : ℝ) := Real.log_nonneg hN01
          calc 20 * (N0 : ℝ) * (84 * (X : ℝ) * (Real.log (N0 : ℝ) + 1)) * (Real.log (X : ℝ)) ^ A
              ≤ 20 * (N0 : ℝ) * (84 * (X : ℝ) * (Real.log (N0 : ℝ) + 1)) * (Real.log (N0 : ℝ)) ^ A :=
                mul_le_mul_of_nonneg_left hpow (by positivity)
            _ = (1680 * (N0 : ℝ) * (Real.log (N0 : ℝ) + 1) * (Real.log (N0 : ℝ)) ^ A) * (X : ℝ) := by ring
            _ ≤ Csmall * (X : ℝ) := by
                refine mul_le_mul_of_nonneg_right ?_ hXpos.le
                dsimp only [Csmall]
                have hNsq : (N0 : ℝ) ≤ (N0 : ℝ) ^ 2 := by nlinarith only [hN01]
                have hfac : 0 ≤ (Real.log (N0 : ℝ) + 1) * (Real.log (N0 : ℝ)) ^ A := by positivity
                nlinarith only [hNsq, hfac]
      _ ≤ max Csmall Cbig * (X : ℝ) / (Real.log (X : ℝ)) ^ A :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCs hXpos.le) (by positivity)
  · -- Main large-X regime: X > N0 ≥ 1024
    have hX_gt : N0 < X := Nat.lt_of_not_le hsmall
    have hX1024 : 1024 ≤ X := by have : 1024 ≤ N0 := le_max_left _ _; omega
    have hX_ge : X0 ≤ (X : ℝ) :=
      (Nat.le_ceil X0).trans (by have : ⌈X0⌉₊ ≤ N0 := le_max_right _ _; exact_mod_cast (by omega : ⌈X0⌉₊ ≤ X))
    obtain ⟨hlog_X40, _⟩ := hX0 (X : ℝ) hX_ge
    have hlogX_ge2 : (2 : ℝ) ≤ Real.log (X : ℝ) := by
      have hexp2 : Real.exp 2 ≤ (1024 : ℝ) := by
        have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have hsq : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        nlinarith only [h1, hsq, Real.exp_pos 1]
      have hX1024_r : (1024 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1024
      have h := Real.log_le_log (Real.exp_pos 2) (hexp2.trans hX1024_r)
      rwa [Real.log_exp] at h
    -- Set U = V = ⌊X^(1/5)⌋₊
    let U : ℕ := ⌊(X : ℝ) ^ (1 / 5 : ℝ)⌋₊
    have hX5_ge4 : (4 : ℝ) ≤ (X : ℝ) ^ (1 / 5 : ℝ) := by
      have h1024 : (4 : ℝ) = (1024 : ℝ) ^ (1 / 5 : ℝ) := by
        have h5 : (1024 : ℝ) = (4 : ℝ) ^ (5 : ℝ) := by norm_num
        rw [h5, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
      rw [h1024]
      exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hX1024) (by norm_num)
    have hU_ge4 : 4 ≤ U := by
      dsimp only [U]; exact Nat.le_floor hX5_ge4
    have hU_le_r : (U : ℝ) ≤ (X : ℝ) ^ (1 / 5 : ℝ) := Nat.floor_le (by positivity)
    have hU_ge_half : (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 5 : ℝ) ≤ (U : ℝ) := by
      have hlt : (X : ℝ) ^ (1 / 5 : ℝ) - 1 < (U : ℝ) := by
        have := Nat.lt_floor_add_one ((X : ℝ) ^ (1 / 5 : ℝ))
        linarith only [this]
      linarith only [hlt, hX5_ge4]
    have hUU_le_r : ((U * U : ℕ) : ℝ) ≤ (X : ℝ) ^ (2 / 5 : ℝ) := by
      push_cast
      have hsq : ((X : ℝ) ^ (1 / 5 : ℝ)) * ((X : ℝ) ^ (1 / 5 : ℝ)) = (X : ℝ) ^ (2 / 5 : ℝ) := by
        rw [← Real.rpow_add hXpos]; congr 1; ring
      calc (U : ℝ) * (U : ℝ) ≤ (X : ℝ) ^ (1 / 5 : ℝ) * (X : ℝ) ^ (1 / 5 : ℝ) :=
            mul_le_mul hU_le_r hU_le_r (Nat.cast_nonneg U) (by positivity)
        _ = (X : ℝ) ^ (2 / 5 : ℝ) := hsq
    have hUU_leX : U * U ≤ X := by
      have h1 : (X : ℝ) ^ (2 / 5 : ℝ) ≤ (X : ℝ) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (2 / 5 : ℝ) ≤ 1)
      exact_mod_cast (hUU_le_r.trans h1)
    have hU_leX : U ≤ X := le_trans (Nat.le_mul_self U) hUU_leX
    have hXU_le : ((X / U : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 - (1 / 10 : ℝ)) := by
      have hUpos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (by omega : 0 < U)
      have hdiv : ((X / U : ℕ) : ℝ) ≤ (X : ℝ) / (U : ℝ) := by
        rw [le_div_iff₀ hUpos]; exact_mod_cast Nat.div_mul_le_self X U
      have h2le : (2 : ℝ) ≤ (X : ℝ) ^ (1 / 10 : ℝ) := by
        have h1 : (2 : ℝ) = (1024 : ℝ) ^ (1 / 10 : ℝ) := by
          have h10 : (1024 : ℝ) = (2 : ℝ) ^ (10 : ℝ) := by norm_num
          rw [h10, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
        rw [h1]
        exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hX1024) (by norm_num)
      have hpow : (X : ℝ) / ((1 / 2 : ℝ) * (X : ℝ) ^ (1 / 5 : ℝ)) = 2 * (X : ℝ) ^ (4 / 5 : ℝ) := by
        have hm : (X : ℝ) ^ (4 / 5 : ℝ) * (X : ℝ) ^ (1 / 5 : ℝ) = (X : ℝ) := by
          rw [← Real.rpow_add hXpos]; norm_num
        rw [div_eq_iff (by positivity)]
        linarith only [hm]
      have hprod : (X : ℝ) ^ (1 / 10 : ℝ) * (X : ℝ) ^ (4 / 5 : ℝ) = (X : ℝ) ^ (1 - (1 / 10 : ℝ)) := by
        rw [← Real.rpow_add hXpos]; congr 1; ring
      calc ((X / U : ℕ) : ℝ) ≤ (X : ℝ) / (U : ℝ) := hdiv
        _ ≤ (X : ℝ) / ((1 / 2 : ℝ) * (X : ℝ) ^ (1 / 5 : ℝ)) :=
            div_le_div_of_nonneg_left hXpos.le (by positivity) hU_ge_half
        _ = 2 * (X : ℝ) ^ (4 / 5 : ℝ) := hpow
        _ ≤ (X : ℝ) ^ (1 / 10 : ℝ) * (X : ℝ) ^ (4 / 5 : ℝ) :=
            mul_le_mul_of_nonneg_right h2le (by positivity)
        _ = (X : ℝ) ^ (1 - (1 / 10 : ℝ)) := hprod
    -- Helper: power-saving crushing lemma: X^(19/20) * (log X + 1)^6 ≤ 64 * X / (log X)^A
    have hcrush : (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 6 ≤
        64 * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
      have hlog1 : Real.log (X : ℝ) + 1 ≤ 2 * Real.log (X : ℝ) := by linarith only [hlogX_ge2]
      have hpow6 : (Real.log (X : ℝ) + 1) ^ 6 ≤ 64 * (Real.log (X : ℝ)) ^ 6 := by
        calc (Real.log (X : ℝ) + 1) ^ 6 ≤ (2 * Real.log (X : ℝ)) ^ 6 :=
              pow_le_pow_left₀ (by positivity) hlog1 6
          _ = 64 * (Real.log (X : ℝ)) ^ 6 := by ring
      have hlog_A6 : (Real.log (X : ℝ)) ^ (A + 6) ≤ (X : ℝ) ^ (1 / 20 : ℝ) := by
        have h1 : (Real.log (X : ℝ)) ^ (A + 6) ≤ (Real.log (X : ℝ)) ^ (A + 10) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogX_ge2]) (by linarith)
        have h2 : (X : ℝ) ^ (1 / 40 : ℝ) ≤ (X : ℝ) ^ (1 / 20 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
        exact h1.trans (hlog_X40.trans h2)
      rw [le_div_iff₀ (by positivity)]
      have hcomb1 : (Real.log (X : ℝ)) ^ 6 * (Real.log (X : ℝ)) ^ A = (Real.log (X : ℝ)) ^ (A + 6) := by
        rw [← Real.rpow_natCast (Real.log (X : ℝ)) 6, ← Real.rpow_add hlogX_pos]; congr 1; push_cast; ring
      have hcomb2 : (X : ℝ) ^ (19 / 20 : ℝ) * (X : ℝ) ^ (1 / 20 : ℝ) = (X : ℝ) := by
        rw [← Real.rpow_add hXpos]; norm_num
      calc (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 6 * (Real.log (X : ℝ)) ^ A
          ≤ (X : ℝ) ^ (19 / 20 : ℝ) * (64 * (Real.log (X : ℝ)) ^ 6) * (Real.log (X : ℝ)) ^ A :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow6 (by positivity)) (by positivity)
        _ = 64 * ((X : ℝ) ^ (19 / 20 : ℝ) * ((Real.log (X : ℝ)) ^ 6 * (Real.log (X : ℝ)) ^ A)) := by ring
        _ = 64 * ((X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ)) ^ (A + 6)) := by rw [hcomb1]
        _ ≤ 64 * ((X : ℝ) ^ (19 / 20 : ℝ) * (X : ℝ) ^ (1 / 20 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_A6 (by positivity)) (by norm_num)
        _ = 64 * (X : ℝ) := by rw [hcomb2]
    have hQ_sqrtX : (Q : ℝ) ≤ Real.sqrt (X : ℝ) := by
      have hlog_ge1 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ (5 * A + 700) :=
        Real.one_le_rpow (by linarith only [hlogX_ge2]) (by linarith only [hA])
      exact hQ_le.trans (div_le_self (Real.sqrt_nonneg _) hlog_ge1)
    -- Bound 1: Main-term adjustment |(4 / gPhi d) * ∑_{z ≤ X, IsCoprime z d} gLambda z - 4 * X / gPhi d|
    have hmain_adj : ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
        |(4 / (gPhi d : ℝ)) * (∑ z ∈ (gPrimaryBall X).filter (fun z => IsCoprime z d), gLambda z) -
          4 * (X : ℝ) / (gPhi d : ℝ)| ≤
        (16000 * Cpsi + 60000) * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
      have hinv_phi : ∑ d ∈ gPrimaryBall Q, (1 : ℝ) / (gPhi d : ℝ) ≤ 1600 * (Real.log (X : ℝ)) ^ 2 := by
        have h1 := sum_inv_gPhi_le hQ
        have hlogQ : Real.log (Q : ℝ) ≤ Real.log (X : ℝ) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < Q)) (by exact_mod_cast hQX)
        have h2 : 20 * (Real.log (Q : ℝ) + 1) ≤ 40 * Real.log (X : ℝ) := by linarith only [hlogQ, hlogX_ge2]
        have h3 : (20 * (Real.log (Q : ℝ) + 1)) ^ 2 ≤ (40 * Real.log (X : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h2 2
        linarith only [h1, h3]
      have hper : ∀ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
          |(4 / (gPhi d : ℝ)) * (∑ z ∈ (gPrimaryBall X).filter (fun z => IsCoprime z d), gLambda z) -
            4 * (X : ℝ) / (gPhi d : ℝ)| ≤
          (4 / (gPhi d : ℝ)) * (Cpsi * (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 2) +
            8 * (Real.log (X : ℝ)) ^ 3) := by
        intro d hd
        have hdb := (Finset.mem_filter.1 hd).1
        have hd0 := isPrimary_ne_zero (mem_gPrimaryBall.1 hdb).1
        have hdX : gnorm d ≤ X := le_trans (mem_gPrimaryBall.1 hdb).2 hQX
        have hrew : (4 / (gPhi d : ℝ)) * (∑ z ∈ (gPrimaryBall X).filter (fun z => IsCoprime z d), gLambda z) -
            4 * (X : ℝ) / (gPhi d : ℝ) =
            (4 / (gPhi d : ℝ)) * ((gPsi X - (X : ℝ)) -
              ∑ z ∈ (gPrimaryBall X).filter (fun z => ¬ IsCoprime z d), gLambda z) := by
          have hpart : ∑ z ∈ (gPrimaryBall X).filter (fun z => IsCoprime z d), gLambda z +
              ∑ z ∈ (gPrimaryBall X).filter (fun z => ¬ IsCoprime z d), gLambda z = gPsi X := by
            rw [Finset.sum_filter_add_sum_filter_not]; rfl
          rw [← hpart]; ring
        rw [hrew, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 / (gPhi d : ℝ))]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 := hpsi X hX
        have h2 := sum_gPrimaryBall_gLambda_not_coprime_le hd0 hX
        have hnc_nn : 0 ≤ ∑ z ∈ (gPrimaryBall X).filter (fun z => ¬ IsCoprime z d), gLambda z :=
          Finset.sum_nonneg fun _ _ => gLambda_nonneg _
        have hlogd : Real.log ((gnorm d : ℝ) + 1) ≤ 2 * Real.log (X : ℝ) := by
          have hle : (gnorm d : ℝ) + 1 ≤ (X : ℝ) ^ 2 := by
            have h1' : (gnorm d : ℝ) ≤ (X : ℝ) := by exact_mod_cast hdX
            have hX2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
            nlinarith only [h1', hX2]
          have := Real.log_le_log (by positivity) hle
          rw [Real.log_pow] at this; push_cast at this; linarith only [this]
        have hnc_le : ∑ z ∈ (gPrimaryBall X).filter (fun z => ¬ IsCoprime z d), gLambda z ≤
            8 * (Real.log (X : ℝ)) ^ 3 := by
          have hmul := mul_le_mul_of_nonneg_right hlogd (sq_nonneg (Real.log (X : ℝ)))
          nlinarith only [h2, hmul]
        calc |(gPsi X - (X : ℝ)) - ∑ z ∈ (gPrimaryBall X).filter (fun z => ¬ IsCoprime z d), gLambda z|
            ≤ |gPsi X - (X : ℝ)| + |∑ z ∈ (gPrimaryBall X).filter (fun z => ¬ IsCoprime z d), gLambda z| :=
              abs_sub _ _
          _ = |gPsi X - (X : ℝ)| + ∑ z ∈ (gPrimaryBall X).filter (fun z => ¬ IsCoprime z d), gLambda z := by
              rw [abs_of_nonneg hnc_nn]
          _ ≤ Cpsi * (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 2) + 8 * (Real.log (X : ℝ)) ^ 3 :=
              (add_le_add h1 hnc_le)
      have hlog3 : (Real.log (X : ℝ)) ^ 3 ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 2) := by
        rw [le_div_iff₀ (by positivity)]
        have h1 : (Real.log (X : ℝ)) ^ 3 * (Real.log (X : ℝ)) ^ (A + 2) = (Real.log (X : ℝ)) ^ (A + 5) := by
          rw [← Real.rpow_natCast (Real.log (X : ℝ)) 3, ← Real.rpow_add hlogX_pos]; congr 1; push_cast; ring
        rw [h1]
        have h2 : (Real.log (X : ℝ)) ^ (A + 5) ≤ (Real.log (X : ℝ)) ^ (A + 10) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogX_ge2]) (by linarith)
        have h3 : (X : ℝ) ^ (1 / 40 : ℝ) ≤ (X : ℝ) := by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (1 / 40 : ℝ) ≤ 1)
        exact h2.trans (hlog_X40.trans h3)
      have hpowA2 : (Real.log (X : ℝ)) ^ 2 / (Real.log (X : ℝ)) ^ (A + 2) = 1 / (Real.log (X : ℝ)) ^ A := by
        have h1 : (Real.log (X : ℝ)) ^ (A + 2) = (Real.log (X : ℝ)) ^ A * (Real.log (X : ℝ)) ^ 2 := by
          rw [Real.rpow_add hlogX_pos, Real.rpow_two]
        rw [h1]; field_simp [hlogX_pos.ne', (Real.rpow_pos_of_pos hlogX_pos A).ne']
      calc ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d), _
          ≤ ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
              (4 / (gPhi d : ℝ)) * ((Cpsi + 8) * (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 2)) := by
            refine Finset.sum_le_sum fun d hd => (hper d hd).trans ?_
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have : Cpsi * (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 2) + 8 * ((X : ℝ) / (Real.log (X : ℝ)) ^ (A + 2)) =
                (Cpsi + 8) * (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 2) := by ring
            linarith only [hlog3, this]
        _ ≤ ∑ d ∈ gPrimaryBall Q,
              (4 / (gPhi d : ℝ)) * ((Cpsi + 8) * (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 2)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
        _ = 4 * ((Cpsi + 8) * (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 2)) *
              ∑ d ∈ gPrimaryBall Q, (1 : ℝ) / (gPhi d : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
        _ ≤ 4 * ((Cpsi + 8) * (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 2)) * (1600 * (Real.log (X : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hinv_phi (by positivity)
        _ = 6400 * (Cpsi + 8) * (X : ℝ) * ((Real.log (X : ℝ)) ^ 2 / (Real.log (X : ℝ)) ^ (A + 2)) := by ring
        _ = 6400 * (Cpsi + 8) * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by rw [hpowA2]; ring
        _ ≤ (16000 * Cpsi + 60000) * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            nlinarith only [hCpsi, hXpos]
    -- Bound 2: Type II via gaussian_bilinear_bv
    let α : GaussianInt → ℂ := fun m => if U < gnorm m then (vaughanA U m : ℂ) else 0
    let β : GaussianInt → ℂ := fun k => if U < gnorm k then (gLambda k : ℂ) else 0
    have hbil_S3 : ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
        ‖gBilinearCongSum X (X / U) (X / U) α β d a - gBilinearMainSum X (X / U) (X / U) α β d‖ ≤
        Cbil * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
      refine hbil X hX Q hQ hQX hQ_le (X / U) (X / U) hXU_le hXU_le α β ?_ ?_ ?_ ?_ a
      · intro m _
        dsimp only [α]
        split_ifs
        · rw [Complex.norm_real, Real.norm_eq_abs, one_mul]; exact abs_vaughanA_le U m
        · rw [norm_zero]; positivity
      · intro k hk
        dsimp only [β]
        split_ifs
        · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gLambda_nonneg k)]
          rcases mem_gPrimaryBall.1 hk with ⟨hkp, hkU⟩
          have hk0 := isPrimary_ne_zero hkp
          have h1 := gLambda_le_log_gnorm hk0
          have h2 : Real.log (gnorm k : ℝ) ≤ Real.log (X : ℝ) :=
            Real.log_le_log (by exact_mod_cast (gnorm_pos_iff k).2 hk0)
              (by exact_mod_cast (le_trans hkU (Nat.div_le_self X U)) : (gnorm k : ℝ) ≤ (X : ℝ))
          linarith only [h1, h2, hlogX_pos]
        · rw [norm_zero]; positivity
      · intro T hT c hcp _ hc_le χ hprim he hχ
        have hTX : T ≤ X := le_trans hT (Nat.div_le_self X U)
        by_cases hTU : T ≤ U
        · have hzero : ∑ k ∈ gPrimaryBall T, β k * gCharEval χ k = 0 := by
            refine Finset.sum_eq_zero fun k hk => ?_
            have hkT := (mem_gPrimaryBall.1 hk).2
            have hnot : ¬ U < gnorm k := by omega
            simp [β, hnot]
          rw [hzero, norm_zero]; positivity
        · push_neg at hTU
          have hsub : gPrimaryBall U ⊆ gPrimaryBall T := fun k hk =>
            mem_gPrimaryBall.2 ⟨(mem_gPrimaryBall.1 hk).1, le_trans (mem_gPrimaryBall.1 hk).2 hTU.le⟩
          have hrew : ∑ k ∈ gPrimaryBall T, β k * gCharEval χ k =
              (∑ k ∈ gPrimaryBall T, (gLambda k : ℂ) * gCharEval χ k) -
              (∑ k ∈ gPrimaryBall U, (gLambda k : ℂ) * gCharEval χ k) := by
            rw [← Finset.sum_sdiff hsub]
            have h1 : ∑ k ∈ gPrimaryBall T \ gPrimaryBall U, β k * gCharEval χ k =
                ∑ k ∈ gPrimaryBall T \ gPrimaryBall U, (gLambda k : ℂ) * gCharEval χ k := by
              refine Finset.sum_congr rfl fun k hk => ?_
              rcases Finset.mem_sdiff.1 hk with ⟨hkt, hnotu⟩
              have hgt : U < gnorm k := by
                by_contra hle; exact hnotu (mem_gPrimaryBall.2 ⟨(mem_gPrimaryBall.1 hkt).1, by omega⟩)
              simp [β, hgt]
            have h2 : ∑ k ∈ gPrimaryBall U, β k * gCharEval χ k = 0 := by
              refine Finset.sum_eq_zero fun k hk => ?_
              have hnot : ¬ U < gnorm k := by have := (mem_gPrimaryBall.1 hk).2; omega
              simp [β, hnot]
            rw [← Finset.sum_sdiff hsub, h1, h2, add_zero]; ring
          rw [hrew]
          have hbT := hsw X hX T hTX c hcp hc_le χ hprim he hχ
          have hbU := hsw X hX U hU_leX c hcp hc_le χ hprim he hχ
          have hU_leT : (U : ℝ) ≤ (T : ℝ) := by exact_mod_cast hTU.le
          have hbU' : Csw * (U : ℝ) / (Real.log (X : ℝ)) ^ (10 * A + 1400) ≤
              Csw * (T : ℝ) / (Real.log (X : ℝ)) ^ (10 * A + 1400) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hU_leT (by positivity)) (by positivity)
          have htri := norm_sub_le (∑ k ∈ gPrimaryBall T, (gLambda k : ℂ) * gCharEval χ k)
            (∑ k ∈ gPrimaryBall U, (gLambda k : ℂ) * gCharEval χ k)
          have hcomb : (Csw * (T : ℝ) / (Real.log (X : ℝ)) ^ (10 * A + 1400) +
              Csw * (X : ℝ) ^ ((1 / 10 : ℝ) / 2) * (Real.log (X : ℝ) + 1)) +
              (Csw * (T : ℝ) / (Real.log (X : ℝ)) ^ (10 * A + 1400) +
              Csw * (X : ℝ) ^ ((1 / 10 : ℝ) / 2) * (Real.log (X : ℝ) + 1)) =
              2 * Csw * (T : ℝ) / (Real.log (X : ℝ)) ^ (10 * A + 1400) +
              2 * Csw * (X : ℝ) ^ ((1 / 10 : ℝ) / 2) * (Real.log (X : ℝ) + 1) := by ring
          linarith only [htri, hbT, hbU, hbU', hcomb]
      · intro h hhp hh2 T hT c hcp _ _ χ _ _ _
        dsimp only [β]
        exact gLambda_shifted_sum_bound hX (le_trans hT (Nat.div_le_self X U)) hhp hh2 hcp χ (fun z => U < gnorm z)
    -- Bound 3: Small-norm truncation z ∈ gPrimaryBall U for Λ, S_1, S_2
    have hsmall_U : ∀ (F : GaussianInt → ℝ),
        (∀ z ∈ gPrimaryBall U, |F z| ≤ (gTau z : ℝ) * Real.log (X : ℝ)) →
        ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
          |(∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall U).filter (fun z => d ∣ a - u * z), F z) -
            (4 / (gPhi d : ℝ)) * ∑ z ∈ (gPrimaryBall U).filter (fun z => IsCoprime z d), F z| ≤
          3 * 10 ^ 7 * (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 6 := by
      intro F hF
      have hsumF : ∑ z ∈ gPrimaryBall U, |F z| ≤ (U : ℝ) * (20 * (Real.log (X : ℝ) + 1)) ^ 4 * Real.log (X : ℝ) := by
        have htau_le : ∑ z ∈ gPrimaryBall U, (gTau z : ℝ) ≤ (U : ℝ) * (20 * (Real.log (U : ℝ) + 1)) ^ 4 := by
          calc ∑ z ∈ gPrimaryBall U, (gTau z : ℝ)
              ≤ ∑ z ∈ gPrimaryBall U, (gTau z : ℝ) ^ 2 :=
                Finset.sum_le_sum fun z hz => by
                  have h1 : (1 : ℝ) ≤ (gTau z : ℝ) := by
                    have hz0 := isPrimary_ne_zero (mem_gPrimaryBall.1 hz).1
                    have : 1 ≤ gTau z := Finset.card_pos.2 ⟨1, mem_gDivisors.2 ⟨hz0, isPrimary_one, one_dvd z⟩⟩
                    exact_mod_cast this
                  nlinarith only [h1]
            _ ≤ (U : ℝ) * (20 * (Real.log (U : ℝ) + 1)) ^ 4 := sum_gTau_sq_le (by omega)
        have hlogU : Real.log (U : ℝ) ≤ Real.log (X : ℝ) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < U)) (by exact_mod_cast hU_leX)
        calc ∑ z ∈ gPrimaryBall U, |F z|
            ≤ ∑ z ∈ gPrimaryBall U, (gTau z : ℝ) * Real.log (X : ℝ) := Finset.sum_le_sum hF
          _ = (∑ z ∈ gPrimaryBall U, (gTau z : ℝ)) * Real.log (X : ℝ) := (Finset.sum_mul _ _ _).symm
          _ ≤ ((U : ℝ) * (20 * (Real.log (U : ℝ) + 1)) ^ 4) * Real.log (X : ℝ) :=
              mul_le_mul_of_nonneg_right htau_le hlogX_pos.le
          _ ≤ (U : ℝ) * (20 * (Real.log (X : ℝ) + 1)) ^ 4 * Real.log (X : ℝ) := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg U)) hlogX_pos.le
              exact pow_le_pow_left₀ (by positivity) (by linarith only [hlogU]) 4
      have hper : ∀ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
          |(∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall U).filter (fun z => d ∣ a - u * z), F z) -
            (4 / (gPhi d : ℝ)) * ∑ z ∈ (gPrimaryBall U).filter (fun z => IsCoprime z d), F z| ≤
          8 * ∑ z ∈ gPrimaryBall U, |F z| := by
        intro d hd
        have hd0 := isPrimary_ne_zero (mem_gPrimaryBall.1 (Finset.mem_filter.1 hd).1).1
        have hphi1 : (1 : ℝ) ≤ (gPhi d : ℝ) := by exact_mod_cast gPhi_pos hd0
        have h1 : |∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall U).filter (fun z => d ∣ a - u * z), F z| ≤
            4 * ∑ z ∈ gPrimaryBall U, |F z| := by
          calc |∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall U).filter (fun z => d ∣ a - u * z), F z|
              ≤ ∑ u ∈ gUnits, |∑ z ∈ (gPrimaryBall U).filter (fun z => d ∣ a - u * z), F z| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _u ∈ gUnits, ∑ z ∈ gPrimaryBall U, |F z| :=
                Finset.sum_le_sum fun _ _ => (Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _)
            _ = 4 * ∑ z ∈ gPrimaryBall U, |F z| := by rw [Finset.sum_const, card_gUnits, nsmul_eq_mul]; norm_num
        have h2 : |(4 / (gPhi d : ℝ)) * ∑ z ∈ (gPrimaryBall U).filter (fun z => IsCoprime z d), F z| ≤
            4 * ∑ z ∈ gPrimaryBall U, |F z| := by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 / (gPhi d : ℝ))]
          have hphi_le : 4 / (gPhi d : ℝ) ≤ 4 := div_le_self (by norm_num) hphi1
          have hsum_le : |∑ z ∈ (gPrimaryBall U).filter (fun z => IsCoprime z d), F z| ≤
              ∑ z ∈ gPrimaryBall U, |F z| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _)
          exact mul_le_mul hphi_le hsum_le (abs_nonneg _) (by norm_num)
        exact (abs_sub _ _).trans (by linarith only [h1, h2])
      have hQU : (Q : ℝ) * (U : ℝ) ≤ (X : ℝ) ^ (19 / 20 : ℝ) := by
        have h1 : Real.sqrt (X : ℝ) * (X : ℝ) ^ (1 / 5 : ℝ) = (X : ℝ) ^ (7 / 10 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hXpos]; congr 1; norm_num
        have h2 : (X : ℝ) ^ (7 / 10 : ℝ) ≤ (X : ℝ) ^ (19 / 20 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
        calc (Q : ℝ) * (U : ℝ) ≤ Real.sqrt (X : ℝ) * (X : ℝ) ^ (1 / 5 : ℝ) :=
              mul_le_mul hQ_sqrtX hU_le_r (Nat.cast_nonneg U) (Real.sqrt_nonneg _)
          _ = (X : ℝ) ^ (7 / 10 : ℝ) := h1
          _ ≤ (X : ℝ) ^ (19 / 20 : ℝ) := h2
      have hcardQ : (((gPrimaryBall Q).filter (fun d => IsCoprime a d)).card : ℝ) ≤ 20 * (Q : ℝ) :=
        (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _) :
          (((gPrimaryBall Q).filter (fun d => IsCoprime a d)).card : ℝ) ≤ ((gPrimaryBall Q).card : ℝ)).trans
          (card_gPrimaryBall_le_twenty hQ)
      have hpow56 : (Real.log (X : ℝ) + 1) ^ 4 * Real.log (X : ℝ) ≤ (Real.log (X : ℝ) + 1) ^ 6 := by
        have h1 : Real.log (X : ℝ) ≤ Real.log (X : ℝ) + 1 := by linarith
        have h2 : (1 : ℝ) ≤ Real.log (X : ℝ) + 1 := by linarith only [hlogX_pos]
        have h3 : (Real.log (X : ℝ) + 1) ^ 4 * Real.log (X : ℝ) ≤ (Real.log (X : ℝ) + 1) ^ 5 := by
          rw [pow_succ]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
        have h4 : (Real.log (X : ℝ) + 1) ^ 5 ≤ (Real.log (X : ℝ) + 1) ^ 6 := by
          rw [pow_succ]; nlinarith only [h2, (by positivity : 0 ≤ (Real.log (X : ℝ) + 1) ^ 5)]
        exact h3.trans h4
      calc ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d), _
          ≤ ∑ _d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d), 8 * ∑ z ∈ gPrimaryBall U, |F z| :=
            Finset.sum_le_sum hper
        _ = (((gPrimaryBall Q).filter (fun d => IsCoprime a d)).card : ℝ) * (8 * ∑ z ∈ gPrimaryBall U, |F z|) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (20 * (Q : ℝ)) * (8 * ((U : ℝ) * (20 * (Real.log (X : ℝ) + 1)) ^ 4 * Real.log (X : ℝ))) :=
            mul_le_mul hcardQ (mul_le_mul_of_nonneg_left hsumF (by norm_num))
              (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)) (by positivity)
        _ = 25600000 * ((Q : ℝ) * (U : ℝ)) * ((Real.log (X : ℝ) + 1) ^ 4 * Real.log (X : ℝ)) := by ring
        _ ≤ 3 * 10 ^ 7 * (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 6 := by
            have h1 : ((Q : ℝ) * (U : ℝ)) * ((Real.log (X : ℝ) + 1) ^ 4 * Real.log (X : ℝ)) ≤
                (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 6 :=
              mul_le_mul hQU hpow56 (by positivity) (by positivity)
            have hnn : 0 ≤ (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 6 := by positivity
            linarith only [h1, hnn]
    -- Define S1, S2 functions on z
    let S1 : GaussianInt → ℝ := fun z =>
      ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U), (gMu m : ℝ) * Real.log (gnorm (primary (z / m)) : ℝ)
    let S2 : GaussianInt → ℝ := fun z =>
      ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U * U), vaughanC U U m
    -- Power bounds for Type I_1 and Type I_2
    have htypeI_pow :
        (2 * Real.log ((X : ℝ) + 1) + 3) *
          (64000 * Real.sqrt (X : ℝ) * Real.sqrt (Q : ℝ) * Real.sqrt (U : ℝ) +
            12000 * (Q : ℝ) * (U : ℝ) +
            (800 * Real.sqrt (X : ℝ) * Real.sqrt (U : ℝ) + 600 * (U : ℝ)) *
              (20 * (Real.log (Q : ℝ) + 1)) ^ 4) +
        Real.log (X : ℝ) *
          (64000 * Real.sqrt (X : ℝ) * Real.sqrt (Q : ℝ) * Real.sqrt ((U * U : ℕ) : ℝ) +
            12000 * (Q : ℝ) * ((U * U : ℕ) : ℝ) +
            (800 * Real.sqrt (X : ℝ) * Real.sqrt ((U * U : ℕ) : ℝ) + 600 * ((U * U : ℕ) : ℝ)) *
              (20 * (Real.log (Q : ℝ) + 1)) ^ 4) ≤
        2 * 10 ^ 9 * (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 6 := by
      have hsqrtQ : Real.sqrt (Q : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        have h1 : (Q : ℝ) ^ (1 / 2 : ℝ) ≤ ((X : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) := by
          refine Real.rpow_le_rpow (Nat.cast_nonneg Q) ?_ (by norm_num)
          rwa [← Real.sqrt_eq_rpow]
        rwa [← Real.rpow_mul hXpos.le, show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num] at h1
      have hsqrtUU : Real.sqrt ((U * U : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 5 : ℝ) := by
        push_cast; rw [Real.sqrt_mul_self (Nat.cast_nonneg U)]; exact hU_le_r
      have hsqrtU : Real.sqrt (U : ℝ) ≤ (X : ℝ) ^ (1 / 5 : ℝ) := by
        calc Real.sqrt (U : ℝ) ≤ (U : ℝ) := by
              have hU1 : (1 : ℝ) ≤ (U : ℝ) := by exact_mod_cast (by omega : 1 ≤ U)
              nlinarith only [Real.sq_sqrt (Nat.cast_nonneg U), Real.sqrt_nonneg (U : ℝ), hU1]
          _ ≤ (X : ℝ) ^ (1 / 5 : ℝ) := hU_le_r
      have hterm_a : Real.sqrt (X : ℝ) * Real.sqrt (Q : ℝ) * Real.sqrt ((U * U : ℕ) : ℝ) ≤ (X : ℝ) ^ (19 / 20 : ℝ) := by
        have h1 : Real.sqrt (X : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 5 : ℝ) = (X : ℝ) ^ (19 / 20 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; congr 1; norm_num
        calc Real.sqrt (X : ℝ) * Real.sqrt (Q : ℝ) * Real.sqrt ((U * U : ℕ) : ℝ)
            ≤ Real.sqrt (X : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 5 : ℝ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hsqrtQ (Real.sqrt_nonneg _)) hsqrtUU
                (Real.sqrt_nonneg _) (by positivity)
          _ = (X : ℝ) ^ (19 / 20 : ℝ) := h1
      have hterm_a' : Real.sqrt (X : ℝ) * Real.sqrt (Q : ℝ) * Real.sqrt (U : ℝ) ≤ (X : ℝ) ^ (19 / 20 : ℝ) := by
        have h1 : Real.sqrt (X : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 5 : ℝ) = (X : ℝ) ^ (19 / 20 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; congr 1; norm_num
        calc Real.sqrt (X : ℝ) * Real.sqrt (Q : ℝ) * Real.sqrt (U : ℝ)
            ≤ Real.sqrt (X : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) * (X : ℝ) ^ (1 / 5 : ℝ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hsqrtQ (Real.sqrt_nonneg _)) hsqrtU
                (Real.sqrt_nonneg _) (by positivity)
          _ = (X : ℝ) ^ (19 / 20 : ℝ) := h1
      have hterm_b : (Q : ℝ) * ((U * U : ℕ) : ℝ) ≤ (X : ℝ) ^ (19 / 20 : ℝ) := by
        have h1 : Real.sqrt (X : ℝ) * (X : ℝ) ^ (2 / 5 : ℝ) = (X : ℝ) ^ (9 / 10 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hXpos]; congr 1; norm_num
        have h2 : (X : ℝ) ^ (9 / 10 : ℝ) ≤ (X : ℝ) ^ (19 / 20 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
        calc (Q : ℝ) * ((U * U : ℕ) : ℝ) ≤ Real.sqrt (X : ℝ) * (X : ℝ) ^ (2 / 5 : ℝ) :=
              mul_le_mul hQ_sqrtX hUU_le_r (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
          _ = (X : ℝ) ^ (9 / 10 : ℝ) := h1
          _ ≤ (X : ℝ) ^ (19 / 20 : ℝ) := h2
      have hterm_b' : (Q : ℝ) * (U : ℝ) ≤ (X : ℝ) ^ (19 / 20 : ℝ) := by
        have hU_UU : (U : ℝ) ≤ ((U * U : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_self U
        exact (mul_le_mul_of_nonneg_left hU_UU (Nat.cast_nonneg Q)).trans hterm_b
      have hterm_c : Real.sqrt (X : ℝ) * Real.sqrt ((U * U : ℕ) : ℝ) ≤ (X : ℝ) ^ (19 / 20 : ℝ) := by
        have hQ1 : (1 : ℝ) ≤ Real.sqrt (Q : ℝ) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hQ)
        have hmul : Real.sqrt (X : ℝ) * Real.sqrt ((U * U : ℕ) : ℝ) ≤
            Real.sqrt (X : ℝ) * Real.sqrt (Q : ℝ) * Real.sqrt ((U * U : ℕ) : ℝ) := by
          have : Real.sqrt (X : ℝ) * 1 ≤ Real.sqrt (X : ℝ) * Real.sqrt (Q : ℝ) :=
            mul_le_mul_of_nonneg_left hQ1 (Real.sqrt_nonneg _)
          nlinarith only [this, Real.sqrt_nonneg ((U * U : ℕ) : ℝ)]
        exact hmul.trans hterm_a
      have hterm_c' : Real.sqrt (X : ℝ) * Real.sqrt (U : ℝ) ≤ (X : ℝ) ^ (19 / 20 : ℝ) := by
        have hU_le : Real.sqrt (U : ℝ) ≤ Real.sqrt ((U * U : ℕ) : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_mul_self U)
        exact (mul_le_mul_of_nonneg_left hU_le (Real.sqrt_nonneg _)).trans hterm_c
      have hterm_d : ((U * U : ℕ) : ℝ) ≤ (X : ℝ) ^ (19 / 20 : ℝ) :=
        hUU_le_r.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
      have hterm_d' : (U : ℝ) ≤ (X : ℝ) ^ (19 / 20 : ℝ) :=
        (by exact_mod_cast Nat.le_mul_self U : (U : ℝ) ≤ ((U * U : ℕ) : ℝ)).trans hterm_d
      have hlogQ_le : Real.log (Q : ℝ) + 1 ≤ Real.log (X : ℝ) + 1 := by
        have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
        have hQXr : (Q : ℝ) ≤ (X : ℝ) := by exact_mod_cast hQX
        have := Real.log_le_log hQpos hQXr
        linarith only [this]
      have hlog_ge1 : (1 : ℝ) ≤ Real.log (X : ℝ) + 1 := by linarith only [hlogX_pos]
      have h204_le : (20 * (Real.log (Q : ℝ) + 1)) ^ 4 ≤ 160000 * (Real.log (X : ℝ) + 1) ^ 4 := by
        calc (20 * (Real.log (Q : ℝ) + 1)) ^ 4 ≤ (20 * (Real.log (X : ℝ) + 1)) ^ 4 :=
              pow_le_pow_left₀ (by positivity) (by linarith only [hlogQ_le]) 4
          _ = 160000 * (Real.log (X : ℝ) + 1) ^ 4 := by ring
      have hlogX1_le : 2 * Real.log ((X : ℝ) + 1) + 3 ≤ 5 * (Real.log (X : ℝ) + 1) := by
        have h1 : (X : ℝ) + 1 ≤ 2 * (X : ℝ) := by linarith only [hX1]
        have h2 : Real.log ((X : ℝ) + 1) ≤ Real.log (2 * (X : ℝ)) := Real.log_le_log (by positivity) h1
        rw [Real.log_mul (by norm_num) hXpos.ne'] at h2
        have hlog2 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
          linarith only [this]
        linarith only [h2, hlog2, hlogX_ge2]
      have hpow4 : (1 : ℝ) ≤ (Real.log (X : ℝ) + 1) ^ 4 := one_le_pow₀ hlog_ge1
      have hpow5 : (Real.log (X : ℝ) + 1) ^ 5 ≤ (Real.log (X : ℝ) + 1) ^ 6 := by
        rw [pow_succ]; nlinarith only [hlog_ge1, (by positivity : 0 ≤ (Real.log (X : ℝ) + 1) ^ 5)]
      have hbracket1 : 64000 * Real.sqrt (X : ℝ) * Real.sqrt (Q : ℝ) * Real.sqrt (U : ℝ) +
          12000 * (Q : ℝ) * (U : ℝ) +
          (800 * Real.sqrt (X : ℝ) * Real.sqrt (U : ℝ) + 600 * (U : ℝ)) * (20 * (Real.log (Q : ℝ) + 1)) ^ 4 ≤
          3 * 10 ^ 8 * (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 4 := by
        have h1 : 64000 * Real.sqrt (X : ℝ) * Real.sqrt (Q : ℝ) * Real.sqrt (U : ℝ) +
            12000 * (Q : ℝ) * (U : ℝ) ≤ 76000 * (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 4 := by
          have ha : 64000 * Real.sqrt (X : ℝ) * Real.sqrt (Q : ℝ) * Real.sqrt (U : ℝ) +
              12000 * (Q : ℝ) * (U : ℝ) ≤ 76000 * (X : ℝ) ^ (19 / 20 : ℝ) := by linarith only [hterm_a', hterm_b']
          have hb : 76000 * (X : ℝ) ^ (19 / 20 : ℝ) ≤
              76000 * (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 4 := by
            nlinarith only [hpow4, (by positivity : 0 ≤ (X : ℝ) ^ (19 / 20 : ℝ))]
          linarith only [ha, hb]
        have h2 : (800 * Real.sqrt (X : ℝ) * Real.sqrt (U : ℝ) + 600 * (U : ℝ)) *
            (20 * (Real.log (Q : ℝ) + 1)) ^ 4 ≤
            224000000 * (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 4 := by
          have hc : 800 * Real.sqrt (X : ℝ) * Real.sqrt (U : ℝ) + 600 * (U : ℝ) ≤
              1400 * (X : ℝ) ^ (19 / 20 : ℝ) := by linarith only [hterm_c', hterm_d']
          calc (800 * Real.sqrt (X : ℝ) * Real.sqrt (U : ℝ) + 600 * (U : ℝ)) *
                (20 * (Real.log (Q : ℝ) + 1)) ^ 4
              ≤ (1400 * (X : ℝ) ^ (19 / 20 : ℝ)) * (160000 * (Real.log (X : ℝ) + 1) ^ 4) :=
                mul_le_mul hc h204_le (by positivity) (by positivity)
            _ = 224000000 * (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 4 := by ring
        have hnn : 0 ≤ (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 4 := by positivity
        linarith only [h1, h2, hnn]
      have hbracket2 : 64000 * Real.sqrt (X : ℝ) * Real.sqrt (Q : ℝ) * Real.sqrt ((U * U : ℕ) : ℝ) +
          12000 * (Q : ℝ) * ((U * U : ℕ) : ℝ) +
          (800 * Real.sqrt (X : ℝ) * Real.sqrt ((U * U : ℕ) : ℝ) + 600 * ((U * U : ℕ) : ℝ)) *
            (20 * (Real.log (Q : ℝ) + 1)) ^ 4 ≤
          3 * 10 ^ 8 * (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 4 := by
        have h1 : 64000 * Real.sqrt (X : ℝ) * Real.sqrt (Q : ℝ) * Real.sqrt ((U * U : ℕ) : ℝ) +
            12000 * (Q : ℝ) * ((U * U : ℕ) : ℝ) ≤ 76000 * (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 4 := by
          have ha : 64000 * Real.sqrt (X : ℝ) * Real.sqrt (Q : ℝ) * Real.sqrt ((U * U : ℕ) : ℝ) +
              12000 * (Q : ℝ) * ((U * U : ℕ) : ℝ) ≤ 76000 * (X : ℝ) ^ (19 / 20 : ℝ) := by
            linarith only [hterm_a, hterm_b]
          have hb : 76000 * (X : ℝ) ^ (19 / 20 : ℝ) ≤
              76000 * (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 4 := by
            nlinarith only [hpow4, (by positivity : 0 ≤ (X : ℝ) ^ (19 / 20 : ℝ))]
          linarith only [ha, hb]
        have h2 : (800 * Real.sqrt (X : ℝ) * Real.sqrt ((U * U : ℕ) : ℝ) + 600 * ((U * U : ℕ) : ℝ)) *
            (20 * (Real.log (Q : ℝ) + 1)) ^ 4 ≤
            224000000 * (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 4 := by
          have hc : 800 * Real.sqrt (X : ℝ) * Real.sqrt ((U * U : ℕ) : ℝ) + 600 * ((U * U : ℕ) : ℝ) ≤
              1400 * (X : ℝ) ^ (19 / 20 : ℝ) := by linarith only [hterm_c, hterm_d]
          calc (800 * Real.sqrt (X : ℝ) * Real.sqrt ((U * U : ℕ) : ℝ) + 600 * ((U * U : ℕ) : ℝ)) *
                (20 * (Real.log (Q : ℝ) + 1)) ^ 4
              ≤ (1400 * (X : ℝ) ^ (19 / 20 : ℝ)) * (160000 * (Real.log (X : ℝ) + 1) ^ 4) :=
                mul_le_mul hc h204_le (by positivity) (by positivity)
            _ = 224000000 * (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 4 := by ring
        have hnn : 0 ≤ (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 4 := by positivity
        linarith only [h1, h2, hnn]
      have hp1 : (2 * Real.log ((X : ℝ) + 1) + 3) *
          (64000 * Real.sqrt (X : ℝ) * Real.sqrt (Q : ℝ) * Real.sqrt (U : ℝ) +
            12000 * (Q : ℝ) * (U : ℝ) +
            (800 * Real.sqrt (X : ℝ) * Real.sqrt (U : ℝ) + 600 * (U : ℝ)) * (20 * (Real.log (Q : ℝ) + 1)) ^ 4) ≤
          15 * 10 ^ 8 * (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 6 := by
        calc _ ≤ (5 * (Real.log (X : ℝ) + 1)) * (3 * 10 ^ 8 * (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 4) :=
              mul_le_mul hlogX1_le hbracket1 (by positivity) (by positivity)
          _ = 15 * 10 ^ 8 * (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 5 := by ring
          _ ≤ 15 * 10 ^ 8 * (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 6 :=
              mul_le_mul_of_nonneg_left hpow5 (by positivity)
      have hp2 : Real.log (X : ℝ) *
          (64000 * Real.sqrt (X : ℝ) * Real.sqrt (Q : ℝ) * Real.sqrt ((U * U : ℕ) : ℝ) +
            12000 * (Q : ℝ) * ((U * U : ℕ) : ℝ) +
            (800 * Real.sqrt (X : ℝ) * Real.sqrt ((U * U : ℕ) : ℝ) + 600 * ((U * U : ℕ) : ℝ)) *
              (20 * (Real.log (Q : ℝ) + 1)) ^ 4) ≤
          3 * 10 ^ 8 * (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 6 := by
        calc _ ≤ (Real.log (X : ℝ) + 1) * (3 * 10 ^ 8 * (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 4) :=
              mul_le_mul (by linarith) hbracket2 (by positivity) (by positivity)
          _ = 3 * 10 ^ 8 * (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 5 := by ring
          _ ≤ 3 * 10 ^ 8 * (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 6 :=
              mul_le_mul_of_nonneg_left hpow5 (by positivity)
      have hnn : 0 ≤ (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 6 := by positivity
      linarith only [hp1, hp2, hnn]
    -- Pointwise Vaughan triangle inequality per d via extracted helper
    have hper_d : ∀ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
        |gPsiCong X d a - 4 * (X : ℝ) / (gPhi d : ℝ)| ≤
          |(4 / (gPhi d : ℝ)) * (∑ z ∈ (gPrimaryBall X).filter (fun z => IsCoprime z d), gLambda z) -
            4 * (X : ℝ) / (gPhi d : ℝ)| +
          |(∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall U).filter (fun z => d ∣ a - u * z), gLambda z) -
            (4 / (gPhi d : ℝ)) * ∑ z ∈ (gPrimaryBall U).filter (fun z => IsCoprime z d), gLambda z| +
          |(∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall U).filter (fun z => d ∣ a - u * z), S1 z) -
            (4 / (gPhi d : ℝ)) * ∑ z ∈ (gPrimaryBall U).filter (fun z => IsCoprime z d), S1 z| +
          |(∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall U).filter (fun z => d ∣ a - u * z), S2 z) -
            (4 / (gPhi d : ℝ)) * ∑ z ∈ (gPrimaryBall U).filter (fun z => IsCoprime z d), S2 z| +
          |(∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall X).filter (fun z => d ∣ a - u * z), S1 z) -
            (4 / (gPhi d : ℝ)) * ∑ z ∈ (gPrimaryBall X).filter (fun z => IsCoprime z d), S1 z| +
          |(∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall X).filter (fun z => d ∣ a - u * z), S2 z) -
            (4 / (gPhi d : ℝ)) * ∑ z ∈ (gPrimaryBall X).filter (fun z => IsCoprime z d), S2 z| +
          ‖gBilinearCongSum X (X / U) (X / U) α β d a - gBilinearMainSum X (X / U) (X / U) α β d‖ := by
      intro d _
      exact vaughan_per_d_triangle (by omega) hU_leX d a
    -- Check pointwise bounds for hsmall_U on gLambda, S1, S2
    have hsm_L := hsmall_U gLambda (fun z hz => by
      have hz0 := isPrimary_ne_zero (mem_gPrimaryBall.1 hz).1
      rw [abs_of_nonneg (gLambda_nonneg z)]
      have htau1 : (1 : ℝ) ≤ (gTau z : ℝ) := by
        exact_mod_cast (Finset.card_pos.2 ⟨1, mem_gDivisors.2 ⟨hz0, isPrimary_one, one_dvd z⟩⟩ : 1 ≤ gTau z)
      have hlogz : Real.log (gnorm z : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log (by exact_mod_cast (gnorm_pos_iff z).2 hz0)
          (by exact_mod_cast (le_trans (mem_gPrimaryBall.1 hz).2 hU_leX) : (gnorm z : ℝ) ≤ (X : ℝ))
      calc gLambda z ≤ Real.log (gnorm z : ℝ) := gLambda_le_log_gnorm hz0
        _ ≤ Real.log (X : ℝ) := hlogz
        _ = 1 * Real.log (X : ℝ) := (one_mul _).symm
        _ ≤ (gTau z : ℝ) * Real.log (X : ℝ) := mul_le_mul_of_nonneg_right htau1 hlogX_pos.le)
    have hsm_S1 := hsmall_U S1 (fun z hz => by
      have hz0 := isPrimary_ne_zero (mem_gPrimaryBall.1 hz).1
      have hzX : gnorm z ≤ X := le_trans (mem_gPrimaryBall.1 hz).2 hU_leX
      dsimp only [S1]
      calc |∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U), (gMu m : ℝ) * Real.log (gnorm (primary (z / m)) : ℝ)|
          ≤ ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U), |(gMu m : ℝ) * Real.log (gnorm (primary (z / m)) : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U), Real.log (X : ℝ) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hmd := (Finset.mem_filter.1 hm).1
            have hq0 := isPrimary_ne_zero (mem_gDivisors.1 (cofactor_mem_gDivisors hmd)).2.1
            have hq_le : gnorm (primary (z / m)) ≤ X :=
              (gnorm_le_of_dvd hz0 (mem_gDivisors.1 (cofactor_mem_gDivisors hmd)).2.2).trans hzX
            have hmu : |(gMu m : ℝ)| ≤ 1 := by unfold gMu; split_ifs <;> simp
            have hlog_nn : 0 ≤ Real.log (gnorm (primary (z / m)) : ℝ) :=
              Real.log_nonneg (by exact_mod_cast (gnorm_pos_iff _).2 hq0)
            rw [abs_mul, abs_of_nonneg hlog_nn]
            calc |(gMu m : ℝ)| * Real.log (gnorm (primary (z / m)) : ℝ)
                ≤ 1 * Real.log (X : ℝ) := mul_le_mul hmu
                  (Real.log_le_log (by exact_mod_cast (gnorm_pos_iff _).2 hq0) (by exact_mod_cast hq_le))
                  hlog_nn zero_le_one
              _ = Real.log (X : ℝ) := one_mul _
        _ ≤ ∑ _m ∈ gDivisors z, Real.log (X : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => hlogX_pos.le
        _ = (gTau z : ℝ) * Real.log (X : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; rfl)
    have hsm_S2 := hsmall_U S2 (fun z hz => by
      have hz0 := isPrimary_ne_zero (mem_gPrimaryBall.1 hz).1
      have hzX : gnorm z ≤ X := le_trans (mem_gPrimaryBall.1 hz).2 hU_leX
      dsimp only [S2]
      calc |∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U * U), vaughanC U U m|
          ≤ ∑ m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U * U), |vaughanC U U m| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _m ∈ (gDivisors z).filter (fun m => gnorm m ≤ U * U), Real.log (X : ℝ) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hmd := (Finset.mem_filter.1 hm).1
            have hm0 := isPrimary_ne_zero (mem_gDivisors.1 hmd).2.1
            have hmX : gnorm m ≤ X := (gnorm_le_of_dvd hz0 (mem_gDivisors.1 hmd).2.2).trans hzX
            exact (abs_vaughanC_le U U hm0).trans
              (Real.log_le_log (by exact_mod_cast (gnorm_pos_iff m).2 hm0) (by exact_mod_cast hmX))
        _ ≤ ∑ _m ∈ gDivisors z, Real.log (X : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => hlogX_pos.le
        _ = (gTau z : ℝ) * Real.log (X : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; rfl)
    have hT1 := typeI_S1_bv_error hX hQ (by omega) hU_leX a
    have hT2 := typeI_S2_bv_error hX hQ (by omega) (by omega) hUU_leX a
    have hsum_all : ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
        |gPsiCong X d a - 4 * (X : ℝ) / (gPhi d : ℝ)| ≤
        ((16000 * Cpsi + 60000) * (X : ℝ) / (Real.log (X : ℝ)) ^ A) +
        3 * (3 * 10 ^ 7 * (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 6) +
        2 * 10 ^ 9 * (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 6 +
        Cbil * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
      have h1 := (Finset.sum_le_sum hper_d).trans_eq (sum_add7 _ _ _ _ _ _ _ _)
      linarith only [h1, hmain_adj, hsm_L, hsm_S1, hsm_S2, hT1, hT2, htypeI_pow, hbil_S3]
    have hCb : Cbig ≤ max Csmall Cbig := le_max_right _ _
    have hfin : ((16000 * Cpsi + 60000) * (X : ℝ) / (Real.log (X : ℝ)) ^ A) +
        3 * (3 * 10 ^ 7 * (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 6) +
        2 * 10 ^ 9 * (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 6 +
        Cbil * (X : ℝ) / (Real.log (X : ℝ)) ^ A ≤
        Cbig * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
      have hpow_tot : 3 * (3 * 10 ^ 7 * (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 6) +
          2 * 10 ^ 9 * (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 6 ≤
          3 * 10 ^ 9 * (64 * (X : ℝ) / (Real.log (X : ℝ)) ^ A) := by
        have hnn : 0 ≤ (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 6 := by positivity
        have hcoef : 3 * (3 * 10 ^ 7 * (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 6) +
            2 * 10 ^ 9 * (X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 6 ≤
            3 * 10 ^ 9 * ((X : ℝ) ^ (19 / 20 : ℝ) * (Real.log (X : ℝ) + 1) ^ 6) := by
          linarith only [hnn]
        exact hcoef.trans (mul_le_mul_of_nonneg_left hcrush (by norm_num))
      have hLHS : ((16000 * Cpsi + 60000) * (X : ℝ) / (Real.log (X : ℝ)) ^ A) +
          3 * 10 ^ 9 * (64 * (X : ℝ) / (Real.log (X : ℝ)) ^ A) +
          Cbil * (X : ℝ) / (Real.log (X : ℝ)) ^ A =
          (Cbil + 16000 * Cpsi + 60000 + 3 * 10 ^ 9 * 64) * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by ring
      have hC_le : Cbil + 16000 * Cpsi + 60000 + 3 * 10 ^ 9 * 64 ≤ Cbig := by
        dsimp only [Cbig]; linarith only [hCpsi]
      calc _ ≤ ((16000 * Cpsi + 60000) * (X : ℝ) / (Real.log (X : ℝ)) ^ A) +
            3 * 10 ^ 9 * (64 * (X : ℝ) / (Real.log (X : ℝ)) ^ A) +
            Cbil * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by linarith only [hpow_tot]
        _ = (Cbil + 16000 * Cpsi + 60000 + 3 * 10 ^ 9 * 64) * (X : ℝ) / (Real.log (X : ℝ)) ^ A := hLHS
        _ ≤ Cbig * (X : ℝ) / (Real.log (X : ℝ)) ^ A :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le hXpos.le) (by positivity)
    exact (hsum_all.trans hfin).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCb hXpos.le) (by positivity))

/-- Elementary norm triangle inequality `gnorm (x - y) ≤ 2 * (gnorm x + gnorm y)`. -/
private lemma gnorm_sub_le_two_mul_add (x y : GaussianInt) :
    gnorm (x - y) ≤ 2 * (gnorm x + gnorm y) := by
  have h1 : (gnorm (x - y) : ℤ) ≤ 2 * ((gnorm x : ℤ) + (gnorm y : ℤ)) := by
    rw [gnorm_eq_int, gnorm_eq_int, gnorm_eq_int]
    change (x.re - y.re) ^ 2 + (x.im - y.im) ^ 2 ≤ 2 * (x.re ^ 2 + x.im ^ 2 + (y.re ^ 2 + y.im ^ 2))
    nlinarith only [sq_nonneg (x.re + y.re), sq_nonneg (x.im + y.im)]
  exact_mod_cast h1

/-- Prime-power difference `∑_{d ≤ Q} |gPsiCong n d a - gThetaCong n d a|` for `n ≤ X` and `gnorm a ≤ X`. -/
lemma sum_gPsiCong_sub_gThetaCong_le :
    ∃ C : ℝ, 0 < C ∧ ∀ n X Q : ℕ, 2 ≤ n → n ≤ X → 1 ≤ Q → Q ≤ X →
      ∀ a : GaussianInt, gnorm a ≤ X →
        ∑ d ∈ gPrimaryBall Q, |gPsiCong n d a - gThetaCong n d a| ≤
          C * (X : ℝ) ^ (5 / 8 : ℝ) * (Real.log (X : ℝ)) ^ 2 +
            20 * (Q : ℝ) * Real.log (X : ℝ) := by
  obtain ⟨Ctau, hCtau, htau⟩ := gTau_le_rpow
  refine ⟨400 * Ctau, by positivity, fun n X Q hn hnX hQ hQX a haX => ?_⟩
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hdiff_eq : ∀ d : GaussianInt,
      gPsiCong n d a - gThetaCong n d a =
        ∑ u ∈ gUnits, ∑ z ∈ (gPrimaryBall n \ gPrimaryPrimes n).filter (fun z => d ∣ a - u * z), gLambda z := by
    intro d
    rw [gThetaCong_eq_units_primary]
    unfold gPsiCong
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hsub : (gPrimaryPrimes n).filter (fun z => d ∣ a - u * z) ⊆
        (gPrimaryBall n).filter (fun z => d ∣ a - u * z) := fun z hz =>
      Finset.mem_filter.2 ⟨Finset.filter_subset _ _ (Finset.mem_filter.1 hz).1, (Finset.mem_filter.1 hz).2⟩
    have hpr : ∑ p ∈ (gPrimaryPrimes n).filter (fun p => d ∣ a - u * p), Real.log (gnorm p : ℝ) =
        ∑ p ∈ (gPrimaryPrimes n).filter (fun p => d ∣ a - u * p), gLambda p :=
      Finset.sum_congr rfl fun p hp => (gLambda_prime (mem_gPrimaryPrimes.1 (Finset.mem_filter.1 hp).1).1).symm
    rw [hpr, ← Finset.sum_sdiff hsub, add_sub_cancel_right]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext z; simp only [Finset.mem_sdiff, Finset.mem_filter]
    tauto
  have hsum_swap : ∑ d ∈ gPrimaryBall Q, |gPsiCong n d a - gThetaCong n d a| =
      ∑ u ∈ gUnits, ∑ z ∈ gPrimaryBall n \ gPrimaryPrimes n,
        (((gPrimaryBall Q).filter (fun d => d ∣ a - u * z)).card : ℝ) * gLambda z := by
    have h1 : ∀ d ∈ gPrimaryBall Q,
        |gPsiCong n d a - gThetaCong n d a| =
          ∑ u ∈ gUnits, ∑ z ∈ gPrimaryBall n \ gPrimaryPrimes n,
            if d ∣ a - u * z then gLambda z else 0 := by
      intro d _
      rw [hdiff_eq d, abs_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => gLambda_nonneg _)]
      refine Finset.sum_congr rfl fun u _ => by rw [Finset.sum_filter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_swap]
  -- Split into pairs (u, z) with a = u * z (at most 1 pair!) and a ≠ u * z
  have hsplit : ∑ u ∈ gUnits, ∑ z ∈ gPrimaryBall n \ gPrimaryPrimes n,
      (((gPrimaryBall Q).filter (fun d => d ∣ a - u * z)).card : ℝ) * gLambda z =
      (∑ p ∈ (gUnits ×ˢ (gPrimaryBall n \ gPrimaryPrimes n)).filter (fun p => a = p.1 * p.2),
        (((gPrimaryBall Q).filter (fun d => d ∣ a - p.1 * p.2)).card : ℝ) * gLambda p.2) +
      (∑ p ∈ (gUnits ×ˢ (gPrimaryBall n \ gPrimaryPrimes n)).filter (fun p => a ≠ p.1 * p.2),
        (((gPrimaryBall Q).filter (fun d => d ∣ a - p.1 * p.2)).card : ℝ) * gLambda p.2) := by
    rw [← Finset.sum_product', Finset.sum_filter_add_sum_filter_not]
  rw [hsplit]
  have hcard_eq : ((gUnits ×ˢ (gPrimaryBall n \ gPrimaryPrimes n)).filter (fun p => a = p.1 * p.2)).card ≤ 1 := by
    refine Finset.card_le_one.2 fun p1 hp1 p2 hp2 => ?_
    rcases Finset.mem_filter.1 hp1 with ⟨hpr1, heq1⟩
    rcases Finset.mem_filter.1 hp2 with ⟨hpr2, heq2⟩
    rcases Finset.mem_product.1 hpr1 with ⟨hu1, hz1⟩
    rcases Finset.mem_product.1 hpr2 with ⟨hu2, hz2⟩
    have h1 := unit_mul_primary_inj ((mem_gUnits_iff p1.1).1 hu1) ((mem_gUnits_iff p2.1).1 hu2)
      (mem_gPrimaryBall.1 (Finset.mem_sdiff.1 hz1).1).1
      (mem_gPrimaryBall.1 (Finset.mem_sdiff.1 hz2).1).1 (heq1.symm.trans heq2)
    exact Prod.ext h1.1 h1.2
  have hpart1 : ∑ p ∈ (gUnits ×ˢ (gPrimaryBall n \ gPrimaryPrimes n)).filter (fun p => a = p.1 * p.2),
      (((gPrimaryBall Q).filter (fun d => d ∣ a - p.1 * p.2)).card : ℝ) * gLambda p.2 ≤
      20 * (Q : ℝ) * Real.log (X : ℝ) := by
    calc _ ≤ ∑ _p ∈ (gUnits ×ˢ (gPrimaryBall n \ gPrimaryPrimes n)).filter (fun p => a = p.1 * p.2),
            (20 * (Q : ℝ)) * Real.log (X : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hz := (Finset.mem_sdiff.1 (Finset.mem_product.1 (Finset.mem_filter.1 hp).1).2).1
          rcases mem_gPrimaryBall.1 hz with ⟨hzp, hzn⟩
          have hz0 := isPrimary_ne_zero hzp
          have hc : (((gPrimaryBall Q).filter (fun d => d ∣ a - p.1 * p.2)).card : ℝ) ≤ 20 * (Q : ℝ) :=
            (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _) :
              (((gPrimaryBall Q).filter (fun d => d ∣ a - p.1 * p.2)).card : ℝ) ≤ ((gPrimaryBall Q).card : ℝ)).trans
              (card_gPrimaryBall_le_twenty hQ)
          have hl : gLambda p.2 ≤ Real.log (X : ℝ) :=
            (gLambda_le_log_gnorm hz0).trans
              (Real.log_le_log (by exact_mod_cast (gnorm_pos_iff p.2).2 hz0)
                (by exact_mod_cast (le_trans hzn hnX) : (gnorm p.2 : ℝ) ≤ (X : ℝ)))
          exact mul_le_mul hc hl (gLambda_nonneg _) (by positivity)
      _ = (((gUnits ×ˢ (gPrimaryBall n \ gPrimaryPrimes n)).filter (fun p => a = p.1 * p.2)).card : ℝ) *
            (20 * (Q : ℝ) * Real.log (X : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * (20 * (Q : ℝ) * Real.log (X : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_eq) (by positivity)
      _ = 20 * (Q : ℝ) * Real.log (X : ℝ) := one_mul _
  have hpart2 : ∑ p ∈ (gUnits ×ˢ (gPrimaryBall n \ gPrimaryPrimes n)).filter (fun p => a ≠ p.1 * p.2),
      (((gPrimaryBall Q).filter (fun d => d ∣ a - p.1 * p.2)).card : ℝ) * gLambda p.2 ≤
      400 * Ctau * (X : ℝ) ^ (5 / 8 : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
    have h4_8 : (4 : ℝ) ^ (1 / 8 : ℝ) ≤ 2 := by
      have h1 : (4 : ℝ) ^ (1 / 8 : ℝ) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have h2 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
        rw [← Real.sqrt_eq_rpow]; norm_num
      linarith only [h1, h2]
    have hper : ∀ p ∈ (gUnits ×ˢ (gPrimaryBall n \ gPrimaryPrimes n)).filter (fun p => a ≠ p.1 * p.2),
        (((gPrimaryBall Q).filter (fun d => d ∣ a - p.1 * p.2)).card : ℝ) * gLambda p.2 ≤
          2 * Ctau * (X : ℝ) ^ (1 / 8 : ℝ) * gLambda p.2 := by
      intro p hp
      rcases Finset.mem_filter.1 hp with ⟨hpr, hne⟩
      rcases Finset.mem_product.1 hpr with ⟨hu, hzs⟩
      have hzb := (Finset.mem_sdiff.1 hzs).1
      have hdiff_ne : a - p.1 * p.2 ≠ 0 := sub_ne_zero.2 hne
      have hsub : (gPrimaryBall Q).filter (fun d => d ∣ a - p.1 * p.2) ⊆ gDivisors (a - p.1 * p.2) := by
        intro d hd
        rcases Finset.mem_filter.1 hd with ⟨hdb, hdvd⟩
        exact mem_gDivisors.2 ⟨hdiff_ne, (mem_gPrimaryBall.1 hdb).1, hdvd⟩
      have hgn_diff : gnorm (a - p.1 * p.2) ≤ 4 * X := by
        have h1 := gnorm_sub_le_two_mul_add a (p.1 * p.2)
        have h2 : gnorm (p.1 * p.2) ≤ X := by
          rw [gnorm_mul, gnorm_unit ((mem_gUnits_iff p.1).1 hu), one_mul]
          exact le_trans (mem_gPrimaryBall.1 hzb).2 hnX
        omega
      have hc : (((gPrimaryBall Q).filter (fun d => d ∣ a - p.1 * p.2)).card : ℝ) ≤
          2 * Ctau * (X : ℝ) ^ (1 / 8 : ℝ) := by
        calc (((gPrimaryBall Q).filter (fun d => d ∣ a - p.1 * p.2)).card : ℝ)
            ≤ (gTau (a - p.1 * p.2) : ℝ) := by exact_mod_cast Finset.card_le_card hsub
          _ ≤ Ctau * (gnorm (a - p.1 * p.2) : ℝ) ^ (1 / 8 : ℝ) := htau _ hdiff_ne
          _ ≤ Ctau * ((4 * X : ℕ) : ℝ) ^ (1 / 8 : ℝ) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hgn_diff) (by norm_num)) hCtau.le
          _ = Ctau * ((4 : ℝ) ^ (1 / 8 : ℝ) * (X : ℝ) ^ (1 / 8 : ℝ)) := by
              push_cast; rw [Real.mul_rpow (by norm_num) hXpos.le]
          _ ≤ 2 * Ctau * (X : ℝ) ^ (1 / 8 : ℝ) := by
              have := mul_le_mul_of_nonneg_right h4_8 (Real.rpow_nonneg hXpos.le (1 / 8 : ℝ))
              nlinarith only [this, hCtau]
      exact mul_le_mul_of_nonneg_right hc (gLambda_nonneg _)
    have hpp : ∑ z ∈ gPrimaryBall n \ gPrimaryPrimes n, gLambda z ≤
        40 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
      have hgt : ∑ z ∈ gPrimaryBall n \ gPrimaryPrimes n, gLambda z = gPsi n - gTheta n := by
        unfold gPsi gTheta
        have hsub : gPrimaryPrimes n ⊆ gPrimaryBall n := Finset.filter_subset _ _
        rw [← Finset.sum_sdiff hsub]
        have hpr : ∑ p ∈ gPrimaryPrimes n, gLambda p = ∑ p ∈ gPrimaryPrimes n, Real.log (gnorm p : ℝ) :=
          Finset.sum_congr rfl fun p hp => gLambda_prime (mem_gPrimaryPrimes.1 hp).1
        linarith only [hpr]
      rw [hgt]
      have hb := (gPsi_sub_gTheta_le n hn).2
      have hsq : Real.sqrt (n : ℝ) ≤ Real.sqrt (X : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hnX)
      have hln : Real.log (n : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast hnX)
      have hln_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      have hln2 : (Real.log (n : ℝ)) ^ 2 ≤ (Real.log (X : ℝ)) ^ 2 := pow_le_pow_left₀ hln_nn hln 2
      have hmul := mul_le_mul hsq hln2 (sq_nonneg _) (Real.sqrt_nonneg _)
      nlinarith only [hb, hmul]
    have hpow58 : (X : ℝ) ^ (1 / 8 : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) ^ (5 / 8 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hXpos]; congr 1; norm_num
    calc _ ≤ ∑ p ∈ (gUnits ×ˢ (gPrimaryBall n \ gPrimaryPrimes n)).filter (fun p => a ≠ p.1 * p.2),
            2 * Ctau * (X : ℝ) ^ (1 / 8 : ℝ) * gLambda p.2 := Finset.sum_le_sum hper
      _ ≤ ∑ p ∈ gUnits ×ˢ (gPrimaryBall n \ gPrimaryPrimes n),
            2 * Ctau * (X : ℝ) ^ (1 / 8 : ℝ) * gLambda p.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
            mul_nonneg (by positivity) (gLambda_nonneg _)
      _ = 4 * (2 * Ctau * (X : ℝ) ^ (1 / 8 : ℝ)) * ∑ z ∈ gPrimaryBall n \ gPrimaryPrimes n, gLambda z := by
          simp only [Finset.sum_product, Finset.sum_const, card_gUnits, nsmul_eq_mul, ← Finset.mul_sum]
          norm_num; ring
      _ ≤ 4 * (2 * Ctau * (X : ℝ) ^ (1 / 8 : ℝ)) * (40 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hpp (by positivity)
      _ = 320 * Ctau * ((X : ℝ) ^ (1 / 8 : ℝ) * Real.sqrt (X : ℝ)) * (Real.log (X : ℝ)) ^ 2 := by ring
      _ = 320 * Ctau * (X : ℝ) ^ (5 / 8 : ℝ) * (Real.log (X : ℝ)) ^ 2 := by rw [hpow58]
      _ ≤ 400 * Ctau * (X : ℝ) ^ (5 / 8 : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
          have : 0 ≤ Ctau * (X : ℝ) ^ (5 / 8 : ℝ) * (Real.log (X : ℝ)) ^ 2 := by positivity
          linarith only [this]
  linarith only [hpart1, hpart2]

/-- Helper: Abel summation tail identity and bound for `gPiCong X d a - 4 * gPi X / gPhi d`. -/
private lemma bv_primeBall_tail_bound {A MΔ : ℝ} (hA : 0 < A) (hMΔ_pos : 0 < MΔ)
    {X Q N1 : ℕ} (hN1_ge8 : 8 ≤ N1) (hN1_ltX : N1 < X)
    (hlogX_ge4 : (4 : ℝ) ≤ Real.log (X : ℝ))
    (hlogN1_ge : (1 / 2 : ℝ) * Real.log (X : ℝ) ≤ Real.log ((N1 + 1 : ℕ) : ℝ))
    (a : GaussianInt)
    (hDelta_clean : ∀ n : ℕ, N1 ≤ n → n ≤ X →
      ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
        |gThetaCong n d a - (4 / (gPhi d : ℝ)) * gTheta n| ≤
        MΔ * (n : ℝ) / (Real.log (X : ℝ)) ^ (A + 2)) :
    ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
      |((gPiCong X d a : ℝ) - 4 * (gPi X : ℝ) / (gPhi d : ℝ)) -
       ((gPiCong N1 d a : ℝ) - 4 * (gPi N1 : ℝ) / (gPhi d : ℝ))| ≤
      10 * MΔ * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith only [hlogX_ge4]
  have hlogX_ge1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by linarith only [hlogX_ge4]
  let Δ : ℕ → GaussianInt → ℝ := fun n d => gThetaCong n d a - (4 / (gPhi d : ℝ)) * gTheta n
  have htail_eq : ∀ d : GaussianInt,
      ((gPiCong X d a : ℝ) - 4 * (gPi X : ℝ) / (gPhi d : ℝ)) -
      ((gPiCong N1 d a : ℝ) - 4 * (gPi N1 : ℝ) / (gPhi d : ℝ)) =
      Δ X d * (1 / Real.log (X : ℝ)) - Δ N1 d * (1 / Real.log ((N1 + 1 : ℕ) : ℝ)) +
      ∑ n ∈ Finset.Ico (N1 + 1) X, Δ n d * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
    intro d
    have hab := abel_sum_diff (fun n => Δ n d) (fun n => 1 / Real.log (n : ℝ)) (by omega : 1 ≤ N1 + 1) (by omega : N1 + 1 ≤ X)
    rw [Nat.add_sub_cancel] at hab
    rw [← hab]
    have hL1 : (gPiCong X d a : ℝ) - (gPiCong N1 d a : ℝ) =
        ∑ n ∈ Finset.Icc (N1 + 1) X, (gThetaCong n d a - gThetaCong (n - 1) d a) * (1 / Real.log (n : ℝ)) := by
      have hsub : (gPrimeBall N1).filter (fun p => d ∣ a - p) ⊆ (gPrimeBall X).filter (fun p => d ∣ a - p) :=
        fun p hp => Finset.mem_filter.2 ⟨mem_gPrimeBall.2 ⟨(mem_gPrimeBall.1 (Finset.mem_filter.1 hp).1).1,
          le_trans (mem_gPrimeBall.1 (Finset.mem_filter.1 hp).1).2 hN1_ltX.le⟩, (Finset.mem_filter.1 hp).2⟩
      unfold gPiCong
      rw [← Nat.cast_sub (Finset.card_le_card hsub), ← Finset.card_sdiff_of_subset hsub]
      have hfib : (((gPrimeBall X).filter (fun p => d ∣ a - p) \
            (gPrimeBall N1).filter (fun p => d ∣ a - p)).card : ℝ) =
          ∑ n ∈ Finset.Icc (N1 + 1) X,
            ((((gPrimeBall X).filter (fun p => d ∣ a - p) \
              (gPrimeBall N1).filter (fun p => d ∣ a - p)).filter (fun p => gnorm p = n)).card : ℝ) := by
        have h1 : (((gPrimeBall X).filter (fun p => d ∣ a - p) \
            (gPrimeBall N1).filter (fun p => d ∣ a - p)).card : ℝ) =
            ∑ _p ∈ (gPrimeBall X).filter (fun p => d ∣ a - p) \
              (gPrimeBall N1).filter (fun p => d ∣ a - p), (1 : ℝ) := by simp
        rw [h1]; symm
        have h2 : ∑ n ∈ Finset.Icc (N1 + 1) X,
            ∑ _p ∈ ((gPrimeBall X).filter (fun p => d ∣ a - p) \
              (gPrimeBall N1).filter (fun p => d ∣ a - p)).filter (fun p => gnorm p = n), (1 : ℝ) =
            ∑ _p ∈ (gPrimeBall X).filter (fun p => d ∣ a - p) \
              (gPrimeBall N1).filter (fun p => d ∣ a - p), (1 : ℝ) := by
          refine Finset.sum_fiberwise_of_maps_to (fun p hp => ?_) _
          rcases Finset.mem_sdiff.1 hp with ⟨hpX, hnotN1⟩
          rcases Finset.mem_filter.1 hpX with ⟨hpb, hdvd⟩
          rcases mem_gPrimeBall.1 hpb with ⟨hpr, hleX⟩
          refine Finset.mem_Icc.2 ⟨?_, hleX⟩
          by_contra hlt
          exact hnotN1 (Finset.mem_filter.2 ⟨mem_gPrimeBall.2 ⟨hpr, by omega⟩, hdvd⟩)
        simpa using h2
      rw [hfib]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hnN : N1 + 1 ≤ n := (Finset.mem_Icc.1 hn).1
      have hnX : n ≤ X := (Finset.mem_Icc.1 hn).2
      have hlogn_ne : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
      have hsub_n : (gPrimeBall (n - 1)).filter (fun p => d ∣ a - p) ⊆
          (gPrimeBall n).filter (fun p => d ∣ a - p) := fun p hp =>
        Finset.mem_filter.2 ⟨mem_gPrimeBall.2 ⟨(mem_gPrimeBall.1 (Finset.mem_filter.1 hp).1).1,
          by have := (mem_gPrimeBall.1 (Finset.mem_filter.1 hp).1).2; omega⟩, (Finset.mem_filter.1 hp).2⟩
      have hsdiff_eq : ((gPrimeBall X).filter (fun p => d ∣ a - p) \
          (gPrimeBall N1).filter (fun p => d ∣ a - p)).filter (fun p => gnorm p = n) =
          (gPrimeBall n).filter (fun p => d ∣ a - p) \ (gPrimeBall (n - 1)).filter (fun p => d ∣ a - p) := by
        ext p; simp only [Finset.mem_filter, Finset.mem_sdiff, mem_gPrimeBall]
        constructor
        · rintro ⟨⟨⟨⟨hpr, _⟩, hdvd⟩, _⟩, rfl⟩; exact ⟨⟨⟨hpr, le_rfl⟩, hdvd⟩, fun h => by omega⟩
        · rintro ⟨⟨⟨hpr, hle⟩, hdvd⟩, hnot⟩
          refine ⟨⟨⟨⟨hpr, le_trans hle hnX⟩, hdvd⟩, ?_⟩, ?_⟩
          · intro h; exact hnot ⟨⟨hpr, by omega⟩, hdvd⟩
          · by_contra hne; exact hnot ⟨⟨hpr, by omega⟩, hdvd⟩
      have hth_diff : gThetaCong n d a - gThetaCong (n - 1) d a =
          ((((gPrimeBall n).filter (fun p => d ∣ a - p) \
            (gPrimeBall (n - 1)).filter (fun p => d ∣ a - p)).card : ℝ)) * Real.log (n : ℝ) := by
        unfold gThetaCong
        rw [← Finset.sum_sdiff hsub_n, add_sub_cancel_right]
        have hcongr : ∑ p ∈ (gPrimeBall n).filter (fun p => d ∣ a - p) \
            (gPrimeBall (n - 1)).filter (fun p => d ∣ a - p), Real.log (gnorm p : ℝ) =
            ∑ _p ∈ (gPrimeBall n).filter (fun p => d ∣ a - p) \
            (gPrimeBall (n - 1)).filter (fun p => d ∣ a - p), Real.log (n : ℝ) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [← hsdiff_eq] at hp; rw [(Finset.mem_filter.1 hp).2]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      rw [hsdiff_eq, hth_diff]; field_simp [hlogn_ne]
    have hL2 : (gPi X : ℝ) - (gPi N1 : ℝ) =
        ∑ n ∈ Finset.Icc (N1 + 1) X, (gTheta n - gTheta (n - 1)) * (1 / Real.log (n : ℝ)) := by
      have hsub : gPrimaryPrimes N1 ⊆ gPrimaryPrimes X := fun p hp =>
        mem_gPrimaryPrimes.2 ⟨(mem_gPrimaryPrimes.1 hp).1, le_trans (mem_gPrimaryPrimes.1 hp).2 hN1_ltX.le⟩
      unfold gPi
      rw [← Nat.cast_sub (Finset.card_le_card hsub), ← Finset.card_sdiff_of_subset hsub]
      have hfib : ((gPrimaryPrimes X \ gPrimaryPrimes N1).card : ℝ) =
          ∑ n ∈ Finset.Icc (N1 + 1) X, (((gPrimaryPrimes X \ gPrimaryPrimes N1).filter (fun p => gnorm p = n)).card : ℝ) := by
        have h1 : ((gPrimaryPrimes X \ gPrimaryPrimes N1).card : ℝ) =
            ∑ _p ∈ gPrimaryPrimes X \ gPrimaryPrimes N1, (1 : ℝ) := by simp
        rw [h1]; symm
        have h2 : ∑ n ∈ Finset.Icc (N1 + 1) X,
            ∑ _p ∈ (gPrimaryPrimes X \ gPrimaryPrimes N1).filter (fun p => gnorm p = n), (1 : ℝ) =
            ∑ _p ∈ gPrimaryPrimes X \ gPrimaryPrimes N1, (1 : ℝ) := by
          refine Finset.sum_fiberwise_of_maps_to (fun p hp => ?_) _
          rcases Finset.mem_sdiff.1 hp with ⟨hpX, hnotN1⟩
          rcases mem_gPrimaryPrimes.1 hpX with ⟨hpr, hleX⟩
          refine Finset.mem_Icc.2 ⟨?_, hleX⟩
          by_contra hlt; exact hnotN1 (mem_gPrimaryPrimes.2 ⟨hpr, by omega⟩)
        simpa using h2
      rw [hfib]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hnN : N1 + 1 ≤ n := (Finset.mem_Icc.1 hn).1
      have hnX : n ≤ X := (Finset.mem_Icc.1 hn).2
      have hlogn_ne : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
      have hfilt : (gPrimaryPrimes X \ gPrimaryPrimes N1).filter (fun p => gnorm p = n) =
          (gPrimaryPrimes n).filter (fun p => gnorm p = n) := by
        ext p; simp only [Finset.mem_filter, Finset.mem_sdiff, mem_gPrimaryPrimes]
        constructor
        · rintro ⟨⟨⟨hpr, _⟩, _⟩, rfl⟩; exact ⟨⟨hpr, le_rfl⟩, rfl⟩
        · rintro ⟨⟨hpr, _⟩, rfl⟩; exact ⟨⟨⟨hpr, hnX⟩, fun h => by omega⟩, rfl⟩
      rw [hfilt, gTheta_diff_eq n (by omega)]; field_simp [hlogn_ne]
    have hcomb : ((gPiCong X d a : ℝ) - 4 * (gPi X : ℝ) / (gPhi d : ℝ)) -
        ((gPiCong N1 d a : ℝ) - 4 * (gPi N1 : ℝ) / (gPhi d : ℝ)) =
        ((gPiCong X d a : ℝ) - (gPiCong N1 d a : ℝ)) - (4 / (gPhi d : ℝ)) * ((gPi X : ℝ) - (gPi N1 : ℝ)) := by ring
    rw [hcomb, hL1, hL2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => by dsimp only [Δ]; ring
  have hper : ∀ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
      |((gPiCong X d a : ℝ) - 4 * (gPi X : ℝ) / (gPhi d : ℝ)) -
       ((gPiCong N1 d a : ℝ) - 4 * (gPi N1 : ℝ) / (gPhi d : ℝ))| ≤
      |Δ X d| * (1 / Real.log (X : ℝ)) + |Δ N1 d| * (1 / Real.log ((N1 + 1 : ℕ) : ℝ)) +
      ∑ n ∈ Finset.Ico (N1 + 1) X, |Δ n d| * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
    intro d _
    rw [htail_eq d]
    have hlogN1_pos : 0 < Real.log ((N1 + 1 : ℕ) : ℝ) := by linarith only [hlogN1_ge, hlogX_pos]
    have htri : |Δ X d * (1 / Real.log (X : ℝ)) - Δ N1 d * (1 / Real.log ((N1 + 1 : ℕ) : ℝ)) +
        ∑ n ∈ Finset.Ico (N1 + 1) X, Δ n d * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))| ≤
        |Δ X d * (1 / Real.log (X : ℝ))| + |Δ N1 d * (1 / Real.log ((N1 + 1 : ℕ) : ℝ))| +
        |∑ n ∈ Finset.Ico (N1 + 1) X, Δ n d * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))| := by
      calc _ ≤ |Δ X d * (1 / Real.log (X : ℝ)) - Δ N1 d * (1 / Real.log ((N1 + 1 : ℕ) : ℝ))| + |_| := abs_add_le _ _
        _ ≤ (|Δ X d * (1 / Real.log (X : ℝ))| + |Δ N1 d * (1 / Real.log ((N1 + 1 : ℕ) : ℝ))|) + |_| :=
            (add_le_add (abs_sub _ _) le_rfl)
    have h1 : |Δ X d * (1 / Real.log (X : ℝ))| = |Δ X d| * (1 / Real.log (X : ℝ)) := by
      rw [abs_mul, abs_of_pos (one_div_pos.2 hlogX_pos)]
    have h2 : |Δ N1 d * (1 / Real.log ((N1 + 1 : ℕ) : ℝ))| = |Δ N1 d| * (1 / Real.log ((N1 + 1 : ℕ) : ℝ)) := by
      rw [abs_mul, abs_of_pos (one_div_pos.2 hlogN1_pos)]
    have h3 : |∑ n ∈ Finset.Ico (N1 + 1) X, Δ n d * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))| ≤
        ∑ n ∈ Finset.Ico (N1 + 1) X, |Δ n d| * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn2 : 2 ≤ n := by have := (Finset.mem_Ico.1 hn).1; omega
      have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hln_le : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast (by omega : n ≤ n + 1))
      have hnn : 0 ≤ 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) :=
        sub_nonneg.2 (one_div_le_one_div_of_le hln_pos hln_le)
      rw [abs_mul, abs_of_nonneg hnn]
    linarith only [htri, h1, h2, h3]
  have hterm1 : (∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d), |Δ X d|) * (1 / Real.log (X : ℝ)) ≤
      MΔ * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
    have hb := hDelta_clean X hN1_ltX.le le_rfl
    have hpow : (Real.log (X : ℝ)) ^ A ≤ (Real.log (X : ℝ)) ^ (A + 2) :=
      Real.rpow_le_rpow_of_exponent_le hlogX_ge1 (by linarith)
    have hinv : 1 / Real.log (X : ℝ) ≤ 1 := div_le_one_of_le₀ hlogX_ge1 hlogX_pos.le
    calc (∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d), |Δ X d|) * (1 / Real.log (X : ℝ))
        ≤ (MΔ * (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 2)) * 1 :=
          mul_le_mul hb hinv (by positivity) (by positivity)
      _ = MΔ * (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 2) := mul_one _
      _ ≤ MΔ * (X : ℝ) / (Real.log (X : ℝ)) ^ A :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
  have hterm2 : (∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d), |Δ N1 d|) *
        (1 / Real.log ((N1 + 1 : ℕ) : ℝ)) ≤
      MΔ * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
    have hb := hDelta_clean N1 le_rfl hN1_ltX.le
    have hpow : (Real.log (X : ℝ)) ^ A ≤ (Real.log (X : ℝ)) ^ (A + 2) :=
      Real.rpow_le_rpow_of_exponent_le hlogX_ge1 (by linarith)
    have hinv : 1 / Real.log ((N1 + 1 : ℕ) : ℝ) ≤ 1 := by
      have hge1 : (1 : ℝ) ≤ Real.log ((N1 + 1 : ℕ) : ℝ) := by linarith only [hlogN1_ge, hlogX_ge4]
      exact div_le_one_of_le₀ hge1 (by linarith only [hge1])
    have hN1X : (N1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hN1_ltX.le
    calc (∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d), |Δ N1 d|) * (1 / Real.log ((N1 + 1 : ℕ) : ℝ))
        ≤ (MΔ * (N1 : ℝ) / (Real.log (X : ℝ)) ^ (A + 2)) * 1 :=
          mul_le_mul hb hinv (by positivity) (by positivity)
      _ = MΔ * (N1 : ℝ) / (Real.log (X : ℝ)) ^ (A + 2) := mul_one _
      _ ≤ MΔ * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
          calc MΔ * (N1 : ℝ) / (Real.log (X : ℝ)) ^ (A + 2)
              ≤ MΔ * (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 2) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN1X hMΔ_pos.le) (by positivity)
            _ ≤ MΔ * (X : ℝ) / (Real.log (X : ℝ)) ^ A :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
  have hterm3 : ∑ n ∈ Finset.Ico (N1 + 1) X,
        (∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d), |Δ n d|) *
          (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) ≤
      4 * MΔ * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
    calc _ ≤ ∑ _n ∈ Finset.Ico (N1 + 1) X, 4 * MΔ / (Real.log (X : ℝ)) ^ A := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hnN : N1 + 1 ≤ n := (Finset.mem_Ico.1 hn).1
          have hnX : n < X := (Finset.mem_Ico.1 hn).2
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + 1)
          have hln_ge : (1 / 2 : ℝ) * Real.log (X : ℝ) ≤ Real.log (n : ℝ) :=
            hlogN1_ge.trans (Real.log_le_log (by positivity) (by exact_mod_cast hnN))
          have hln_pos : 0 < Real.log (n : ℝ) := by linarith only [hln_ge, hlogX_pos]
          have hln1_ge : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
            Real.log_le_log hn_pos (by exact_mod_cast (by omega : n ≤ n + 1))
          have hln1_pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) := lt_of_lt_of_le hln_pos hln1_ge
          have hdiff_nn : 0 ≤ 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) :=
            sub_nonneg.2 (one_div_le_one_div_of_le hln_pos hln1_ge)
          have hdiff_le : 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) ≤
              4 / ((n : ℝ) * (Real.log (X : ℝ)) ^ 2) := by
            have hsub_log : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
              rw [← Real.log_div hn1_pos.ne' hn_pos.ne']
              have h1 := Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
              have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
              have h2 : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
                field_simp [hn_pos.ne']; linarith only [hcast]
              linarith only [h1, h2]
            have hrew : 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) =
                (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) /
                  (Real.log (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) := by
              field_simp [hln_pos.ne', hln1_pos.ne']
            rw [hrew]
            have hden : (1 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 2 ≤ Real.log (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) := by
              have h1 : (1 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 := by
                have := pow_le_pow_left₀ (by positivity) hln_ge 2
                linarith only [this]
              have h2 : (Real.log (n : ℝ)) ^ 2 ≤ Real.log (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) := by
                rw [sq]; exact mul_le_mul_of_nonneg_left hln1_ge hln_pos.le
              exact h1.trans h2
            calc (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) /
                  (Real.log (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ))
                ≤ (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / ((1 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 2) :=
                  div_le_div_of_nonneg_left (sub_nonneg.2 hln1_ge) (by positivity) hden
              _ ≤ (1 / (n : ℝ)) / ((1 / 4 : ℝ) * (Real.log (X : ℝ)) ^ 2) :=
                  div_le_div_of_nonneg_right hsub_log (by positivity)
              _ = 4 / ((n : ℝ) * (Real.log (X : ℝ)) ^ 2) := by field_simp [hn_pos.ne', hlogX_pos.ne']
          have hpow_ge : (Real.log (X : ℝ)) ^ A ≤ (Real.log (X : ℝ)) ^ (A + 2) * (Real.log (X : ℝ)) ^ 2 := by
            have h1 : (Real.log (X : ℝ)) ^ A ≤ (Real.log (X : ℝ)) ^ (A + 2) :=
              Real.rpow_le_rpow_of_exponent_le hlogX_ge1 (by linarith)
            have h2 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 := by nlinarith only [hlogX_ge4]
            nlinarith only [h1, h2, (by positivity : 0 ≤ (Real.log (X : ℝ)) ^ (A + 2))]
          have hDc := hDelta_clean n (by omega) hnX.le
          calc (∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d), |Δ n d|) *
                (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))
              ≤ (MΔ * (n : ℝ) / (Real.log (X : ℝ)) ^ (A + 2)) * (4 / ((n : ℝ) * (Real.log (X : ℝ)) ^ 2)) :=
                mul_le_mul hDc hdiff_le hdiff_nn (by positivity)
            _ = 4 * MΔ / ((Real.log (X : ℝ)) ^ (A + 2) * (Real.log (X : ℝ)) ^ 2) := by
                field_simp [hn_pos.ne', hlogX_pos.ne', (Real.rpow_pos_of_pos hlogX_pos (A + 2)).ne']
            _ ≤ 4 * MΔ / (Real.log (X : ℝ)) ^ A :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_ge
      _ = ((Finset.Ico (N1 + 1) X).card : ℝ) * (4 * MΔ / (Real.log (X : ℝ)) ^ A) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (X : ℝ) * (4 * MΔ / (Real.log (X : ℝ)) ^ A) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [Nat.card_Ico]; exact_mod_cast (by omega : X - (N1 + 1) ≤ X)
      _ = 4 * MΔ * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by ring
  calc ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d), _
      ≤ ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
          (|Δ X d| * (1 / Real.log (X : ℝ)) + |Δ N1 d| * (1 / Real.log ((N1 + 1 : ℕ) : ℝ)) +
            ∑ n ∈ Finset.Ico (N1 + 1) X, |Δ n d| * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) :=
        Finset.sum_le_sum hper
    _ = (∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d), |Δ X d|) * (1 / Real.log (X : ℝ)) +
        (∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d), |Δ N1 d|) * (1 / Real.log ((N1 + 1 : ℕ) : ℝ)) +
        ∑ n ∈ Finset.Ico (N1 + 1) X,
          (∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d), |Δ n d|) *
            (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ => by rw [Finset.sum_mul]
    _ ≤ MΔ * (X : ℝ) / (Real.log (X : ℝ)) ^ A + MΔ * (X : ℝ) / (Real.log (X : ℝ)) ^ A +
        4 * MΔ * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by linarith only [hterm1, hterm2, hterm3]
    _ ≤ 10 * MΔ * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
        have hnn : 0 ≤ MΔ * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by positivity
        have h10 : MΔ * (X : ℝ) / (Real.log (X : ℝ)) ^ A + MΔ * (X : ℝ) / (Real.log (X : ℝ)) ^ A +
            4 * MΔ * (X : ℝ) / (Real.log (X : ℝ)) ^ A + 4 * (MΔ * (X : ℝ) / (Real.log (X : ℝ)) ^ A) =
            10 * MΔ * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by ring
        linarith only [hnn, h10]

/-- Gaussian Bombieri–Vinogradov theorem for unweighted prime counts `gPiCong X d a`. -/
theorem gaussian_bv_primeBall_count (A : ℝ) (hA : 0 < A) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ Q : ℕ, 1 ≤ Q → Q ≤ X → (Q : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ B →
        ∀ a : GaussianInt, gnorm a ≤ X →
          ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
            |(gPiCong X d a : ℝ) - 4 * (gPi X : ℝ) / (gPhi d : ℝ)| ≤
            C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  let A' : ℝ := A + 2
  let B0 : ℝ := 5 * A' + 700
  let B : ℝ := B0 + (A + 3) / 2 + 2
  obtain ⟨Cbv, hCbv, hbv⟩ := gaussian_bv_gLambda A' (by dsimp only [A']; linarith only [hA])
  obtain ⟨Cth, hCth, hth⟩ := gTheta_error (A + 4) (by linarith only [hA])
  obtain ⟨Cpp, hCpp, hpp⟩ := sum_gPsiCong_sub_gThetaCong_le
  have hev1 := OAI.LargePrimeGaps.eventually_log_rpow_le_rpow (A + 10) (by norm_num : (0 : ℝ) < 1 / 8)
  have hev2 : ∀ᶠ x : ℝ in atTop, Real.exp 4 ≤ x := eventually_ge_atTop _
  have hev := hev1.and hev2
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X0, hX0⟩ := hev
  let N0 : ℕ := max 64 ⌈X0⌉₊
  let Csmall : ℝ := 10000 * (N0 : ℝ) ^ 2 * (Real.log (N0 : ℝ)) ^ A + 1
  let Cbig : ℝ := 10 ^ 6 * (Cbv + Cth + Cpp + 1) * (2 : ℝ) ^ (A + 6)
  refine ⟨B, max Csmall Cbig, by dsimp only [B, B0, A']; linarith only [hA],
    lt_of_lt_of_le (by dsimp only [Cbig]; positivity) (le_max_right _ _), ?_⟩
  intro X hX Q hQ hQX hQ_le a haX
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  by_cases hsmall : X ≤ N0
  · have hQ_leN : Q ≤ N0 := le_trans hQX hsmall
    have hlogX_leN : Real.log (X : ℝ) ≤ Real.log (N0 : ℝ) :=
      Real.log_le_log hXpos (by exact_mod_cast hsmall)
    have hper : ∀ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
        |(gPiCong X d a : ℝ) - 4 * (gPi X : ℝ) / (gPhi d : ℝ)| ≤ 160 * (X : ℝ) := by
      intro d hd
      have hd0 := isPrimary_ne_zero (mem_gPrimaryBall.1 (Finset.mem_filter.1 hd).1).1
      have hphi1 : (1 : ℝ) ≤ (gPhi d : ℝ) := by exact_mod_cast gPhi_pos hd0
      have hpi_le : (gPi X : ℝ) ≤ 20 * (X : ℝ) :=
        (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _) :
          (gPi X : ℝ) ≤ ((gPrimaryBall X).card : ℝ)).trans (card_gPrimaryBall_le_twenty (by omega))
      have hcong_le : (gPiCong X d a : ℝ) ≤ 80 * (X : ℝ) := by
        have h1 : gPiCong X d a ≤ (gPrimeBall X).card := Finset.card_le_card (Finset.filter_subset _ _)
        have h2 : ((gPrimeBall X).card : ℝ) = 4 * (gPi X : ℝ) := by exact_mod_cast card_gPrimeBall X
        have h1' : (gPiCong X d a : ℝ) ≤ ((gPrimeBall X).card : ℝ) := by exact_mod_cast h1
        linarith only [h1', h2, hpi_le]
      have hmain_le : 4 * (gPi X : ℝ) / (gPhi d : ℝ) ≤ 80 * (X : ℝ) := by
        have := div_le_self (by positivity : 0 ≤ 4 * (gPi X : ℝ)) hphi1
        linarith only [this, hpi_le]
      rw [abs_le]
      constructor <;> linarith only [hcong_le, hmain_le,
        (Nat.cast_nonneg (gPiCong X d a) : (0 : ℝ) ≤ (gPiCong X d a : ℝ)),
        (by positivity : 0 ≤ 4 * (gPi X : ℝ) / (gPhi d : ℝ))]
    have hcardQ : (((gPrimaryBall Q).filter (fun d => IsCoprime a d)).card : ℝ) ≤ 20 * (N0 : ℝ) :=
      (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _) :
        (((gPrimaryBall Q).filter (fun d => IsCoprime a d)).card : ℝ) ≤ ((gPrimaryBall Q).card : ℝ)).trans
        ((card_gPrimaryBall_le_twenty hQ).trans (by
          have : (Q : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast hQ_leN
          linarith only [this]))
    have hCs : Csmall ≤ max Csmall Cbig := le_max_left _ _
    calc ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
          |(gPiCong X d a : ℝ) - 4 * (gPi X : ℝ) / (gPhi d : ℝ)|
        ≤ ∑ _d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d), 160 * (X : ℝ) := Finset.sum_le_sum hper
      _ = (((gPrimaryBall Q).filter (fun d => IsCoprime a d)).card : ℝ) * (160 * (X : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (20 * (N0 : ℝ)) * (160 * (X : ℝ)) :=
          mul_le_mul_of_nonneg_right hcardQ (by positivity)
      _ ≤ Csmall * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
          rw [le_div_iff₀ (by positivity)]
          have hpow : (Real.log (X : ℝ)) ^ A ≤ (Real.log (N0 : ℝ)) ^ A :=
            Real.rpow_le_rpow hlogX_pos.le hlogX_leN hA.le
          have hN01 : (1 : ℝ) ≤ (N0 : ℝ) := by
            have : 1 ≤ N0 := le_trans (by norm_num : 1 ≤ 64) (le_max_left _ _)
            exact_mod_cast this
          have hNsq : (N0 : ℝ) ≤ (N0 : ℝ) ^ 2 := by nlinarith only [hN01]
          calc 20 * (N0 : ℝ) * (160 * (X : ℝ)) * (Real.log (X : ℝ)) ^ A
              ≤ 3200 * (N0 : ℝ) * (Real.log (N0 : ℝ)) ^ A * (X : ℝ) := by
                have := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 3200 * (N0 : ℝ) * (X : ℝ))
                linarith only [this]
            _ ≤ Csmall * (X : ℝ) := by
                refine mul_le_mul_of_nonneg_right ?_ hXpos.le
                dsimp only [Csmall]
                have : 0 ≤ (Real.log (N0 : ℝ)) ^ A := Real.rpow_nonneg (Real.log_nonneg hN01) A
                nlinarith only [hNsq, this]
      _ ≤ max Csmall Cbig * (X : ℝ) / (Real.log (X : ℝ)) ^ A :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCs hXpos.le) (by positivity)
  · -- Large X > N0 ≥ 64
    have hX_gt : N0 < X := Nat.lt_of_not_le hsmall
    have hX_ge : X0 ≤ (X : ℝ) :=
      (Nat.le_ceil X0).trans (by have : ⌈X0⌉₊ ≤ N0 := le_max_right _ _; exact_mod_cast (by omega : ⌈X0⌉₊ ≤ X))
    obtain ⟨hlog_X8, hX_exp4⟩ := hX0 (X : ℝ) hX_ge
    have hlogX_ge4 : (4 : ℝ) ≤ Real.log (X : ℝ) := by
      have := Real.log_le_log (Real.exp_pos 4) hX_exp4
      rwa [Real.log_exp] at this
    have hlogX_ge1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by linarith only [hlogX_ge4]
    have hlog_A3_le : (Real.log (X : ℝ)) ^ (A + 3) ≤ (X : ℝ) ^ (1 / 8 : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hlogX_ge1 (by linarith)).trans hlog_X8
    have hX_div_ge : (X : ℝ) ^ (7 / 8 : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 3) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : (X : ℝ) ^ (7 / 8 : ℝ) * (X : ℝ) ^ (1 / 8 : ℝ) = (X : ℝ) := by
        rw [← Real.rpow_add hXpos]; norm_num
      calc (X : ℝ) ^ (7 / 8 : ℝ) * (Real.log (X : ℝ)) ^ (A + 3)
          ≤ (X : ℝ) ^ (7 / 8 : ℝ) * (X : ℝ) ^ (1 / 8 : ℝ) :=
            mul_le_mul_of_nonneg_left hlog_A3_le (by positivity)
        _ = (X : ℝ) := h1
    let N1 : ℕ := ⌊(X : ℝ) / (Real.log (X : ℝ)) ^ (A + 3)⌋₊
    have hX78_ge8 : (8 : ℝ) ≤ (X : ℝ) ^ (7 / 8 : ℝ) := by
      have h64 : 64 ≤ X := by have : 64 ≤ N0 := le_max_left _ _; omega
      have h1 : (8 : ℝ) ≤ (64 : ℝ) ^ (7 / 8 : ℝ) := by
        have h2 : (8 : ℝ) = (64 : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.sqrt_eq_rpow]; norm_num
        rw [h2]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      exact h1.trans (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast h64) (by norm_num))
    have hN1_ge8 : 8 ≤ N1 := by
      dsimp only [N1]; exact Nat.le_floor (hX78_ge8.trans hX_div_ge)
    have hN1_le_r : (N1 : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 3) := Nat.floor_le (by positivity)
    have hN1_ge_half : (1 / 2 : ℝ) * ((X : ℝ) / (Real.log (X : ℝ)) ^ (A + 3)) ≤ (N1 : ℝ) := by
      have hlt : (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 3) - 1 < (N1 : ℝ) := by
        have := Nat.lt_floor_add_one ((X : ℝ) / (Real.log (X : ℝ)) ^ (A + 3))
        linarith only [this]
      linarith only [hlt, hX78_ge8, hX_div_ge]
    have hN1_ltX : N1 < X := by
      have hlog_gt2 : (2 : ℝ) < (Real.log (X : ℝ)) ^ (A + 3) := by
        have h1 : (4 : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 : ℝ) := by rwa [Real.rpow_one]
        have h2 : (Real.log (X : ℝ)) ^ (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ (A + 3) :=
          Real.rpow_le_rpow_of_exponent_le hlogX_ge1 (by linarith only [hA])
        linarith only [h1, h2]
      have hdiv_lt : (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 3) < (X : ℝ) := by
        rw [div_lt_iff₀ (by positivity)]; nlinarith only [hlog_gt2, hXpos]
      have : (N1 : ℝ) < (X : ℝ) := lt_of_le_of_lt hN1_le_r hdiv_lt
      exact_mod_cast this
    have hQ_sqrtX : (Q : ℝ) ≤ Real.sqrt (X : ℝ) := by
      have h1 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ B :=
        Real.one_le_rpow hlogX_ge1 (by dsimp only [B, B0, A']; linarith only [hA])
      exact hQ_le.trans (div_le_self (Real.sqrt_nonneg _) h1)
    have hQ_leN1 : Q ≤ N1 := by
      have h1 : Real.sqrt (X : ℝ) ≤ (1 / 2 : ℝ) * (X : ℝ) ^ (7 / 8 : ℝ) := by
        have hX38 : (2 : ℝ) ≤ (X : ℝ) ^ (3 / 8 : ℝ) := by
          have h64 : 64 ≤ X := by have : 64 ≤ N0 := le_max_left _ _; omega
          have h2 : (2 : ℝ) ≤ (64 : ℝ) ^ (3 / 8 : ℝ) := by
            have h3 : (2 : ℝ) = (64 : ℝ) ^ (1 / 6 : ℝ) := by
              have h6 : (64 : ℝ) = (2 : ℝ) ^ (6 : ℝ) := by norm_num
              rw [h6, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
            rw [h3]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          exact h2.trans (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast h64) (by norm_num))
        have hprod : Real.sqrt (X : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ) = (X : ℝ) ^ (7 / 8 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hXpos]; congr 1; norm_num
        nlinarith only [hX38, hprod, Real.sqrt_nonneg (X : ℝ)]
      have h2 : (Q : ℝ) ≤ (N1 : ℝ) :=
        hQ_sqrtX.trans (h1.trans ((mul_le_mul_of_nonneg_left hX_div_ge (by norm_num)).trans hN1_ge_half))
      exact_mod_cast h2
    have hinv_phi : ∑ d ∈ gPrimaryBall Q, (1 : ℝ) / (gPhi d : ℝ) ≤ 1600 * (Real.log (X : ℝ)) ^ 2 := by
      have h1 := sum_inv_gPhi_le hQ
      have hlogQ : Real.log (Q : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < Q)) (by exact_mod_cast hQX)
      have h2 : (20 * (Real.log (Q : ℝ) + 1)) ^ 2 ≤ (40 * Real.log (X : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith only [hlogQ, hlogX_ge4]) 2
      linarith only [h1, h2]
    -- Part 1: Small primes gnorm p ≤ N1
    have hpart_small : ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
        ((gPiCong N1 d a : ℝ) + 4 * (gPi N1 : ℝ) / (gPhi d : ℝ)) ≤
        2 * 10 ^ 5 * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
      have hpiN1 : (gPi N1 : ℝ) ≤ 20 * (N1 : ℝ) :=
        (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _) :
          (gPi N1 : ℝ) ≤ ((gPrimaryBall N1).card : ℝ)).trans (card_gPrimaryBall_le_twenty (by omega))
      have hcong_disk : ∀ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
          (gPiCong N1 d a : ℝ) ≤
            4 * (N1 : ℝ) / (gnorm d : ℝ) + 10 * Real.sqrt (N1 : ℝ) / Real.sqrt (gnorm d : ℝ) + 29 := by
        intro d hd
        have hd0 := isPrimary_ne_zero (mem_gPrimaryBall.1 (Finset.mem_filter.1 hd).1).1
        have hsub : (gPrimeBall N1).filter (fun p => d ∣ a - p) ⊆ (gBall N1).filter (fun z => d ∣ z - a) := by
          intro p hp
          rcases Finset.mem_filter.1 hp with ⟨hpb, hdvd⟩
          exact Finset.mem_filter.2 ⟨mem_gBall.2 (mem_gPrimeBall.1 hpb).2, dvd_sub_comm.1 hdvd⟩
        have h1 : (gPiCong N1 d a : ℝ) ≤ (((gBall N1).filter (fun z => d ∣ z - a)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        have hdisk := (abs_le.1 (congruence_disk_card N1 hd0 a)).2
        have hpi4 : Real.pi * (N1 : ℝ) / (gnorm d : ℝ) ≤ 4 * (N1 : ℝ) / (gnorm d : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
          nlinarith only [Real.pi_lt_four, Nat.cast_nonneg (α := ℝ) N1]
        rw [Real.sqrt_div (Nat.cast_nonneg N1), ← mul_div_assoc (10 : ℝ)] at hdisk
        linarith only [h1, hdisk, hpi4]
      have hsum_cong : ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d), (gPiCong N1 d a : ℝ) ≤
          5000 * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
        have h1 : ∑ d ∈ gPrimaryBall Q, (1 : ℝ) / (gnorm d : ℝ) ≤ 40 * Real.log (X : ℝ) := by
          have hs := sum_inv_gnorm_le hQ
          have hlogQ : Real.log (Q : ℝ) ≤ Real.log (X : ℝ) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < Q)) (by exact_mod_cast hQX)
          linarith only [hs, hlogQ, hlogX_ge4]
        have h2 : ∑ d ∈ gPrimaryBall Q, (1 : ℝ) / Real.sqrt (gnorm d : ℝ) ≤ 80 * Real.sqrt (Q : ℝ) :=
          sum_inv_sqrt_gnorm_le hQ
        have h3 : ((gPrimaryBall Q).card : ℝ) ≤ 20 * (Q : ℝ) := card_gPrimaryBall_le_twenty hQ
        have hbound : ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d), (gPiCong N1 d a : ℝ) ≤
            160 * (N1 : ℝ) * Real.log (X : ℝ) + 800 * Real.sqrt (N1 : ℝ) * Real.sqrt (Q : ℝ) + 580 * (Q : ℝ) := by
          calc ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d), (gPiCong N1 d a : ℝ)
              ≤ ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
                  (4 * (N1 : ℝ) / (gnorm d : ℝ) + 10 * Real.sqrt (N1 : ℝ) / Real.sqrt (gnorm d : ℝ) + 29) :=
                Finset.sum_le_sum hcong_disk
            _ ≤ ∑ d ∈ gPrimaryBall Q,
                  (4 * (N1 : ℝ) / (gnorm d : ℝ) + 10 * Real.sqrt (N1 : ℝ) / Real.sqrt (gnorm d : ℝ) + 29) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
            _ = 4 * (N1 : ℝ) * (∑ d ∈ gPrimaryBall Q, (1 : ℝ) / (gnorm d : ℝ)) +
                10 * Real.sqrt (N1 : ℝ) * (∑ d ∈ gPrimaryBall Q, (1 : ℝ) / Real.sqrt (gnorm d : ℝ)) +
                29 * ((gPrimaryBall Q).card : ℝ) := by
                simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
                congr 1; congr 1
                · refine Finset.sum_congr rfl fun d _ => by ring
                · refine Finset.sum_congr rfl fun d _ => by ring
                · ring
            _ ≤ 4 * (N1 : ℝ) * (40 * Real.log (X : ℝ)) +
                10 * Real.sqrt (N1 : ℝ) * (80 * Real.sqrt (Q : ℝ)) + 29 * (20 * (Q : ℝ)) := by
                have ha := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * (N1 : ℝ))
                have hb := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 10 * Real.sqrt (N1 : ℝ))
                linarith only [ha, hb, h3]
            _ = 160 * (N1 : ℝ) * Real.log (X : ℝ) + 800 * Real.sqrt (N1 : ℝ) * Real.sqrt (Q : ℝ) + 580 * (Q : ℝ) := by ring
        have ht1 : (N1 : ℝ) * Real.log (X : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
          have hpow : (Real.log (X : ℝ)) ^ A * Real.log (X : ℝ) ≤ (Real.log (X : ℝ)) ^ (A + 3) := by
            rw [← Real.rpow_add_one hlogX_pos.ne']
            exact Real.rpow_le_rpow_of_exponent_le hlogX_ge1 (by linarith)
          rw [le_div_iff₀ (by positivity)]
          calc (N1 : ℝ) * Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ A
              = (N1 : ℝ) * ((Real.log (X : ℝ)) ^ A * Real.log (X : ℝ)) := by ring
            _ ≤ ((X : ℝ) / (Real.log (X : ℝ)) ^ (A + 3)) * (Real.log (X : ℝ)) ^ (A + 3) :=
                mul_le_mul hN1_le_r hpow (by positivity) (by positivity)
            _ = (X : ℝ) := div_mul_cancel₀ _ (by positivity)
        have hX34 : (X : ℝ) ^ (3 / 4 : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
          rw [le_div_iff₀ (by positivity)]
          have hlogA : (Real.log (X : ℝ)) ^ A ≤ (X : ℝ) ^ (1 / 4 : ℝ) :=
            (Real.rpow_le_rpow_of_exponent_le hlogX_ge1 (by linarith)).trans
              (hlog_X8.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)))
          have hmul : (X : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) = (X : ℝ) := by
            rw [← Real.rpow_add hXpos]; norm_num
          calc (X : ℝ) ^ (3 / 4 : ℝ) * (Real.log (X : ℝ)) ^ A
              ≤ (X : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left hlogA (by positivity)
            _ = (X : ℝ) := hmul
        have ht2 : Real.sqrt (N1 : ℝ) * Real.sqrt (Q : ℝ) ≤ (X : ℝ) ^ (3 / 4 : ℝ) := by
          have hsqN : Real.sqrt (N1 : ℝ) ≤ Real.sqrt (X : ℝ) :=
            Real.sqrt_le_sqrt (by exact_mod_cast hN1_ltX.le)
          have hsqQ : Real.sqrt (Q : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
            rw [Real.sqrt_eq_rpow]
            have h1' : (Q : ℝ) ^ (1 / 2 : ℝ) ≤ ((X : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (Nat.cast_nonneg Q) (by rwa [← Real.sqrt_eq_rpow]) (by norm_num)
            rwa [← Real.rpow_mul hXpos.le, show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num] at h1'
          have hmul : Real.sqrt (X : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) = (X : ℝ) ^ (3 / 4 : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add hXpos]; congr 1; norm_num
          exact (mul_le_mul hsqN hsqQ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq hmul
        have ht3 : (Q : ℝ) ≤ (X : ℝ) ^ (3 / 4 : ℝ) :=
          hQ_sqrtX.trans (by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
        have h5000 : 5000 * ((X : ℝ) / (Real.log (X : ℝ)) ^ A) = 5000 * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by ring
        linarith only [hbound, ht1, ht2, ht3, hX34, h5000, (by positivity : 0 ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ A)]
      have hsum_main : ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
          4 * (gPi N1 : ℝ) / (gPhi d : ℝ) ≤ 150000 * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
        have hpow : (Real.log (X : ℝ)) ^ 2 / (Real.log (X : ℝ)) ^ (A + 3) ≤ 1 / (Real.log (X : ℝ)) ^ A := by
          have h1 : (Real.log (X : ℝ)) ^ A * (Real.log (X : ℝ)) ^ 2 ≤ (Real.log (X : ℝ)) ^ (A + 3) := by
            rw [← Real.rpow_natCast (Real.log (X : ℝ)) 2, ← Real.rpow_add hlogX_pos]
            exact Real.rpow_le_rpow_of_exponent_le hlogX_ge1 (by push_cast; linarith)
          rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
          linarith only [h1]
        calc ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d), 4 * (gPi N1 : ℝ) / (gPhi d : ℝ)
            ≤ ∑ d ∈ gPrimaryBall Q, 4 * (gPi N1 : ℝ) / (gPhi d : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
          _ = 4 * (gPi N1 : ℝ) * ∑ d ∈ gPrimaryBall Q, (1 : ℝ) / (gPhi d : ℝ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
          _ ≤ 4 * (20 * ((X : ℝ) / (Real.log (X : ℝ)) ^ (A + 3))) * (1600 * (Real.log (X : ℝ)) ^ 2) :=
              mul_le_mul (by linarith only [hpiN1, hN1_le_r]) hinv_phi
                (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
          _ = 128000 * (X : ℝ) * ((Real.log (X : ℝ)) ^ 2 / (Real.log (X : ℝ)) ^ (A + 3)) := by ring
          _ ≤ 128000 * (X : ℝ) * (1 / (Real.log (X : ℝ)) ^ A) :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = 128000 * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by ring
          _ ≤ 150000 * (X : ℝ) / (Real.log (X : ℝ)) ^ A :=
              div_le_div_of_nonneg_right (by linarith only [hXpos]) (by positivity)
      rw [Finset.sum_add_distrib]
      have h200 : 5000 * (X : ℝ) / (Real.log (X : ℝ)) ^ A + 150000 * (X : ℝ) / (Real.log (X : ℝ)) ^ A +
          45000 * ((X : ℝ) / (Real.log (X : ℝ)) ^ A) = 2 * 10 ^ 5 * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by ring
      linarith only [hsum_cong, hsum_main, h200, (by positivity : 0 ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ A)]
    -- Part 2: Large primes N1 < gnorm p ≤ X via Abel summation on Δ(n, d) = gThetaCong n d a - (4/gPhi d) * gTheta n
    let Δ : ℕ → GaussianInt → ℝ := fun n d => gThetaCong n d a - (4 / (gPhi d : ℝ)) * gTheta n
    -- Uniform bound on ∑_{d ≤ Q, IsCoprime a d} |Δ n d| for all n ∈ [N1, X]
    have hDelta_sum : ∀ n : ℕ, N1 ≤ n → n ≤ X →
        ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d), |Δ n d| ≤
          (Cbv + 6400 * Cth) * (2 : ℝ) ^ (A + 4) * (n : ℝ) / (Real.log (X : ℝ)) ^ (A + 2) +
          Cpp * (X : ℝ) ^ (5 / 8 : ℝ) * (Real.log (X : ℝ)) ^ 2 +
          20 * (Q : ℝ) * Real.log (X : ℝ) := by
      intro n hnN1 hnX
      have hn2 : 2 ≤ n := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hQn : Q ≤ n := le_trans hQ_leN1 hnN1
      have hlogn_ge : (1 / 2 : ℝ) * Real.log (X : ℝ) ≤ Real.log (n : ℝ) := by
        have h1 : (X : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) := by
          have h2 : (X : ℝ) ^ (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * (X : ℝ) ^ (7 / 8 : ℝ) := by
            have h64 : 64 ≤ X := by have : 64 ≤ N0 := le_max_left _ _; omega
            have hX38 : (2 : ℝ) ≤ (X : ℝ) ^ (3 / 8 : ℝ) := by
              have h3 : (2 : ℝ) = (64 : ℝ) ^ (1 / 6 : ℝ) := by
                have h6 : (64 : ℝ) = (2 : ℝ) ^ (6 : ℝ) := by norm_num
                rw [h6, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
              exact (h3 ▸ Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 / 6 : ℝ) ≤ 3 / 8)).trans
                (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast h64) (by norm_num))
            have hmul : (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ) = (X : ℝ) ^ (7 / 8 : ℝ) := by
              rw [← Real.rpow_add hXpos]; congr 1; norm_num
            nlinarith only [hX38, hmul, Real.rpow_nonneg hXpos.le (1 / 2 : ℝ)]
          exact h2.trans ((mul_le_mul_of_nonneg_left hX_div_ge (by norm_num)).trans
            (hN1_ge_half.trans (by exact_mod_cast hnN1)))
        have hlog := Real.log_le_log (by positivity) h1
        rwa [Real.log_rpow hXpos] at hlog
      have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn_ge, hlogX_pos]
      have hlogn_le : Real.log (n : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log hn_pos (by exact_mod_cast hnX)
      have hQ_n : (Q : ℝ) ≤ Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ B0 := by
        have hsqrt_n : Real.sqrt (X : ℝ) / (2 * (Real.log (X : ℝ)) ^ ((A + 3) / 2)) ≤ Real.sqrt (n : ℝ) := by
          have hn_ge : (1 / 4 : ℝ) * ((X : ℝ) / (Real.log (X : ℝ)) ^ (A + 3)) ≤ (n : ℝ) := by
            have h0 : 0 ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 3) := by positivity
            have h1 := hN1_ge_half.trans (by exact_mod_cast hnN1 : (N1 : ℝ) ≤ (n : ℝ))
            linarith only [h0, h1]
          have hsq := Real.sqrt_le_sqrt hn_ge
          have hrew : Real.sqrt ((1 / 4 : ℝ) * ((X : ℝ) / (Real.log (X : ℝ)) ^ (A + 3))) =
              Real.sqrt (X : ℝ) / (2 * (Real.log (X : ℝ)) ^ ((A + 3) / 2)) := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_div hXpos.le]
            have hs4 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
              rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            have hsl : Real.sqrt ((Real.log (X : ℝ)) ^ (A + 3)) = (Real.log (X : ℝ)) ^ ((A + 3) / 2) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hlogX_pos.le]; congr 1; ring
            rw [hs4, hsl]; ring
          rwa [hrew] at hsq
        have hB_split : (Real.log (X : ℝ)) ^ B =
            (Real.log (X : ℝ)) ^ B0 * (Real.log (X : ℝ)) ^ ((A + 3) / 2) * (Real.log (X : ℝ)) ^ 2 := by
          dsimp only [B]
          rw [Real.rpow_add hlogX_pos, Real.rpow_add hlogX_pos, Real.rpow_two]
        have h2_le_l2 : (2 : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 := by nlinarith only [hlogX_ge4]
        calc (Q : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ B := hQ_le
          _ = (Real.sqrt (X : ℝ) / ((Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ ((A + 3) / 2))) /
                (Real.log (X : ℝ)) ^ B0 := by
              rw [hB_split]; field_simp [hlogX_pos.ne']
          _ ≤ (Real.sqrt (X : ℝ) / (2 * (Real.log (X : ℝ)) ^ ((A + 3) / 2))) /
                (Real.log (X : ℝ)) ^ B0 := by
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              refine div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) ?_
              exact mul_le_mul_of_nonneg_right h2_le_l2 (by positivity)
          _ ≤ Real.sqrt (n : ℝ) / (Real.log (X : ℝ)) ^ B0 :=
              div_le_div_of_nonneg_right hsqrt_n (by positivity)
          _ ≤ Real.sqrt (n : ℝ) / (Real.log (n : ℝ)) ^ B0 :=
              div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity)
                (Real.rpow_le_rpow hlogn_pos.le hlogn_le (by dsimp only [B0, A']; linarith only [hA]))
      have hbv_n := hbv n hn2 Q hQ hQn hQ_n a
      have hpp_n := hpp n X Q hn2 hnX hQ hQX a haX
      have hth_n := hth n hn2
      have htri_d : ∀ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
          |Δ n d| ≤ |gPsiCong n d a - gThetaCong n d a| + |gPsiCong n d a - 4 * (n : ℝ) / (gPhi d : ℝ)| +
            (4 / (gPhi d : ℝ)) * |gTheta n - (n : ℝ)| := by
        intro d _
        have heq : Δ n d = -(gPsiCong n d a - gThetaCong n d a) + (gPsiCong n d a - 4 * (n : ℝ) / (gPhi d : ℝ)) -
            (4 / (gPhi d : ℝ)) * (gTheta n - (n : ℝ)) := by dsimp only [Δ]; ring
        rw [heq]
        calc |-(gPsiCong n d a - gThetaCong n d a) + (gPsiCong n d a - 4 * (n : ℝ) / (gPhi d : ℝ)) -
              (4 / (gPhi d : ℝ)) * (gTheta n - (n : ℝ))|
            ≤ |-(gPsiCong n d a - gThetaCong n d a) + (gPsiCong n d a - 4 * (n : ℝ) / (gPhi d : ℝ))| +
              |(4 / (gPhi d : ℝ)) * (gTheta n - (n : ℝ))| := abs_sub _ _
          _ ≤ (|-(gPsiCong n d a - gThetaCong n d a)| + |gPsiCong n d a - 4 * (n : ℝ) / (gPhi d : ℝ)|) +
              (4 / (gPhi d : ℝ)) * |gTheta n - (n : ℝ)| := by
              rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 / (gPhi d : ℝ))]
              exact (add_le_add (abs_add_le _ _) le_rfl)
          _ = _ := by rw [abs_neg]
      have hbv_X : Cbv * (n : ℝ) / (Real.log (n : ℝ)) ^ A' ≤
          Cbv * (2 : ℝ) ^ (A + 4) * (n : ℝ) / (Real.log (X : ℝ)) ^ (A + 2) := by
        have h1 : ((1 / 2 : ℝ) * Real.log (X : ℝ)) ^ A' ≤ (Real.log (n : ℝ)) ^ A' :=
          Real.rpow_le_rpow (by positivity) hlogn_ge (by dsimp only [A']; linarith only [hA])
        have h2 : (2 : ℝ) ^ A' ≤ (2 : ℝ) ^ (A + 4) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp only [A']; linarith)
        have hrew : Cbv * (n : ℝ) / ((1 / 2 : ℝ) * Real.log (X : ℝ)) ^ A' =
            Cbv * (2 : ℝ) ^ A' * (n : ℝ) / (Real.log (X : ℝ)) ^ (A + 2) := by
          rw [Real.mul_rpow (by norm_num) hlogX_pos.le]
          have hinv : ((1 / 2 : ℝ) ^ A')⁻¹ = (2 : ℝ) ^ A' := by
            rw [← Real.inv_rpow (by norm_num), one_div, inv_inv]
          dsimp only [A']
          rw [div_mul_eq_div_div, div_right_comm, div_eq_mul_inv (Cbv * (n : ℝ) / (Real.log (X : ℝ)) ^ (A + 2)), hinv]; ring
        calc Cbv * (n : ℝ) / (Real.log (n : ℝ)) ^ A'
            ≤ Cbv * (n : ℝ) / ((1 / 2 : ℝ) * Real.log (X : ℝ)) ^ A' :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) h1
          _ = Cbv * (2 : ℝ) ^ A' * (n : ℝ) / (Real.log (X : ℝ)) ^ (A + 2) := hrew
          _ ≤ Cbv * (2 : ℝ) ^ (A + 4) * (n : ℝ) / (Real.log (X : ℝ)) ^ (A + 2) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h2 hCbv.le) hn_pos.le) (by positivity)
      have hth_X : ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
          (4 / (gPhi d : ℝ)) * |gTheta n - (n : ℝ)| ≤
          6400 * Cth * (2 : ℝ) ^ (A + 4) * (n : ℝ) / (Real.log (X : ℝ)) ^ (A + 2) := by
        have h1 : ((1 / 2 : ℝ) * Real.log (X : ℝ)) ^ (A + 4) ≤ (Real.log (n : ℝ)) ^ (A + 4) :=
          Real.rpow_le_rpow (by positivity) hlogn_ge (by linarith only [hA])
        have hrew : Cth * (n : ℝ) / ((1 / 2 : ℝ) * Real.log (X : ℝ)) ^ (A + 4) =
            Cth * (2 : ℝ) ^ (A + 4) * (n : ℝ) / (Real.log (X : ℝ)) ^ (A + 4) := by
          rw [Real.mul_rpow (by norm_num) hlogX_pos.le]
          have hinv : ((1 / 2 : ℝ) ^ (A + 4))⁻¹ = (2 : ℝ) ^ (A + 4) := by
            rw [← Real.inv_rpow (by norm_num), one_div, inv_inv]
          rw [div_mul_eq_div_div, div_right_comm, div_eq_mul_inv (Cth * (n : ℝ) / (Real.log (X : ℝ)) ^ (A + 4)), hinv]; ring
        have hpow : (Real.log (X : ℝ)) ^ 2 / (Real.log (X : ℝ)) ^ (A + 4) = 1 / (Real.log (X : ℝ)) ^ (A + 2) := by
          have ha : (Real.log (X : ℝ)) ^ (A + 4) = (Real.log (X : ℝ)) ^ (A + 2) * (Real.log (X : ℝ)) ^ 2 := by
            rw [← Real.rpow_natCast (Real.log (X : ℝ)) 2, ← Real.rpow_add hlogX_pos]; congr 1; push_cast; ring
          rw [ha]; field_simp [hlogX_pos.ne', (Real.rpow_pos_of_pos hlogX_pos (A + 2)).ne']
        calc ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d), (4 / (gPhi d : ℝ)) * |gTheta n - (n : ℝ)|
            ≤ ∑ d ∈ gPrimaryBall Q, (4 / (gPhi d : ℝ)) * |gTheta n - (n : ℝ)| :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
          _ = 4 * |gTheta n - (n : ℝ)| * ∑ d ∈ gPrimaryBall Q, (1 : ℝ) / (gPhi d : ℝ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
          _ ≤ 4 * (Cth * (2 : ℝ) ^ (A + 4) * (n : ℝ) / (Real.log (X : ℝ)) ^ (A + 4)) *
                (1600 * (Real.log (X : ℝ)) ^ 2) := by
              refine mul_le_mul ?_ hinv_phi (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
              have := hth_n.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity) h1).trans_eq hrew)
              linarith only [this]
          _ = 6400 * Cth * (2 : ℝ) ^ (A + 4) * (n : ℝ) *
                ((Real.log (X : ℝ)) ^ 2 / (Real.log (X : ℝ)) ^ (A + 4)) := by ring
          _ = 6400 * Cth * (2 : ℝ) ^ (A + 4) * (n : ℝ) / (Real.log (X : ℝ)) ^ (A + 2) := by rw [hpow]; ring
      have hpp_sub : ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
          |gPsiCong n d a - gThetaCong n d a| ≤
          Cpp * (X : ℝ) ^ (5 / 8 : ℝ) * (Real.log (X : ℝ)) ^ 2 + 20 * (Q : ℝ) * Real.log (X : ℝ) :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _).trans hpp_n
      have h1 := Finset.sum_le_sum htri_d
      simp only [Finset.sum_add_distrib] at h1
      have hcomb : Cbv * (2 : ℝ) ^ (A + 4) * (n : ℝ) / (Real.log (X : ℝ)) ^ (A + 2) +
          6400 * Cth * (2 : ℝ) ^ (A + 4) * (n : ℝ) / (Real.log (X : ℝ)) ^ (A + 2) =
          (Cbv + 6400 * Cth) * (2 : ℝ) ^ (A + 4) * (n : ℝ) / (Real.log (X : ℝ)) ^ (A + 2) := by ring
      linarith only [h1, hpp_sub, hbv_n, hbv_X, hth_X, hcomb]
    -- Lower bound on log(N1 + 1)
    have hlogN1_ge : (1 / 2 : ℝ) * Real.log (X : ℝ) ≤ Real.log ((N1 + 1 : ℕ) : ℝ) := by
      have h1 : (X : ℝ) ^ (1 / 2 : ℝ) ≤ ((N1 + 1 : ℕ) : ℝ) := by
        have h2 : (X : ℝ) ^ (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * (X : ℝ) ^ (7 / 8 : ℝ) := by
          have h64 : 64 ≤ X := by have : 64 ≤ N0 := le_max_left _ _; omega
          have hX38 : (2 : ℝ) ≤ (X : ℝ) ^ (3 / 8 : ℝ) := by
            have h3 : (2 : ℝ) = (64 : ℝ) ^ (1 / 6 : ℝ) := by
              have h6 : (64 : ℝ) = (2 : ℝ) ^ (6 : ℝ) := by norm_num
              rw [h6, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
            exact (h3 ▸ Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 / 6 : ℝ) ≤ 3 / 8)).trans
              (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast h64) (by norm_num))
          have hmul : (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ) = (X : ℝ) ^ (7 / 8 : ℝ) := by
            rw [← Real.rpow_add hXpos]; congr 1; norm_num
          nlinarith only [hX38, hmul, Real.rpow_nonneg hXpos.le (1 / 2 : ℝ)]
        exact h2.trans ((mul_le_mul_of_nonneg_left hX_div_ge (by norm_num)).trans
          (hN1_ge_half.trans (by exact_mod_cast (by omega : N1 ≤ N1 + 1))))
      have hlog := Real.log_le_log (by positivity) h1
      rwa [Real.log_rpow hXpos] at hlog
    have hpp_crush : Cpp * (X : ℝ) ^ (5 / 8 : ℝ) * (Real.log (X : ℝ)) ^ 2 + 20 * (Q : ℝ) * Real.log (X : ℝ) ≤
        (Cpp + 20) * (X : ℝ) / (Real.log (X : ℝ)) ^ (2 * A + 6) := by
      have hQ_le58 : (Q : ℝ) ≤ (X : ℝ) ^ (5 / 8 : ℝ) :=
        hQ_sqrtX.trans (by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
      have hlog_sq : (Real.log (X : ℝ)) ^ (2 * A + 20) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
        have hsq := pow_le_pow_left₀ (by positivity) hlog_X8 2
        have hL : ((Real.log (X : ℝ)) ^ (A + 10)) ^ 2 = (Real.log (X : ℝ)) ^ (2 * A + 20) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hlogX_pos.le]; congr 1; push_cast; ring
        have hR : ((X : ℝ) ^ (1 / 8 : ℝ)) ^ 2 = (X : ℝ) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; congr 1; push_cast; norm_num
        rwa [hL, hR] at hsq
      have hlog_le : (Real.log (X : ℝ)) ^ (2 * A + 8) ≤ (X : ℝ) ^ (3 / 8 : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hlogX_ge1 (by linarith)).trans
          (hlog_sq.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)))
      have h1 : (X : ℝ) ^ (5 / 8 : ℝ) * (Real.log (X : ℝ)) ^ 2 ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ (2 * A + 6) := by
        rw [le_div_iff₀ (by positivity)]
        have ha : (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ (2 * A + 6) = (Real.log (X : ℝ)) ^ (2 * A + 8) := by
          rw [← Real.rpow_natCast (Real.log (X : ℝ)) 2, ← Real.rpow_add hlogX_pos]; congr 1; push_cast; ring
        have hb : (X : ℝ) ^ (5 / 8 : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ) = (X : ℝ) := by
          rw [← Real.rpow_add hXpos]; norm_num
        calc (X : ℝ) ^ (5 / 8 : ℝ) * (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ (2 * A + 6)
            = (X : ℝ) ^ (5 / 8 : ℝ) * ((Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ (2 * A + 6)) := by ring
          _ = (X : ℝ) ^ (5 / 8 : ℝ) * (Real.log (X : ℝ)) ^ (2 * A + 8) := by rw [ha]
          _ ≤ (X : ℝ) ^ (5 / 8 : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ) := mul_le_mul_of_nonneg_left hlog_le (by positivity)
          _ = (X : ℝ) := hb
      have h2 : (Q : ℝ) * Real.log (X : ℝ) ≤ (X : ℝ) ^ (5 / 8 : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
        have hl : Real.log (X : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 := by nlinarith only [hlogX_ge4]
        exact mul_le_mul hQ_le58 hl hlogX_pos.le (by positivity)
      have hcomb : Cpp * ((X : ℝ) / (Real.log (X : ℝ)) ^ (2 * A + 6)) +
          20 * ((X : ℝ) / (Real.log (X : ℝ)) ^ (2 * A + 6)) =
          (Cpp + 20) * (X : ℝ) / (Real.log (X : ℝ)) ^ (2 * A + 6) := by ring
      nlinarith only [h1, h2, hCpp, hcomb]
    let MΔ : ℝ := (Cbv + 6400 * Cth) * (2 : ℝ) ^ (A + 4) + 2 * (Cpp + 20)
    have hMΔ_pos : 0 < MΔ := by dsimp only [MΔ]; positivity
    have hDelta_clean : ∀ n : ℕ, N1 ≤ n → n ≤ X →
        ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d), |Δ n d| ≤
          MΔ * (n : ℝ) / (Real.log (X : ℝ)) ^ (A + 2) := by
      intro n hnN1 hnX
      have h1 := hDelta_sum n hnN1 hnX
      have hX_le_n : (X : ℝ) / (Real.log (X : ℝ)) ^ (2 * A + 6) ≤ 2 * (n : ℝ) / (Real.log (X : ℝ)) ^ (A + 2) := by
        have hstep1 : (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 3) ≤ 2 * (n : ℝ) := by
          have : (N1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN1
          linarith only [hN1_ge_half, this]
        have hpow : (Real.log (X : ℝ)) ^ (2 * A + 6) =
            (Real.log (X : ℝ)) ^ (A + 3) * (Real.log (X : ℝ)) ^ (A + 3) := by
          rw [← Real.rpow_add hlogX_pos]; congr 1; ring
        have hpow_le : (Real.log (X : ℝ)) ^ (A + 2) ≤ (Real.log (X : ℝ)) ^ (A + 3) :=
          Real.rpow_le_rpow_of_exponent_le hlogX_ge1 (by linarith)
        calc (X : ℝ) / (Real.log (X : ℝ)) ^ (2 * A + 6)
            = ((X : ℝ) / (Real.log (X : ℝ)) ^ (A + 3)) / (Real.log (X : ℝ)) ^ (A + 3) := by
              rw [hpow, div_mul_eq_div_div]
          _ ≤ (2 * (n : ℝ)) / (Real.log (X : ℝ)) ^ (A + 3) :=
              div_le_div_of_nonneg_right hstep1 (by positivity)
          _ ≤ (2 * (n : ℝ)) / (Real.log (X : ℝ)) ^ (A + 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le
      have hpp_n : Cpp * (X : ℝ) ^ (5 / 8 : ℝ) * (Real.log (X : ℝ)) ^ 2 + 20 * (Q : ℝ) * Real.log (X : ℝ) ≤
          2 * (Cpp + 20) * (n : ℝ) / (Real.log (X : ℝ)) ^ (A + 2) := by
        have hmul := mul_le_mul_of_nonneg_left hX_le_n (by linarith only [hCpp] : 0 ≤ Cpp + 20)
        have hrew : (Cpp + 20) * (2 * (n : ℝ) / (Real.log (X : ℝ)) ^ (A + 2)) =
            2 * (Cpp + 20) * (n : ℝ) / (Real.log (X : ℝ)) ^ (A + 2) := by ring
        have hrew2 : (Cpp + 20) * ((X : ℝ) / (Real.log (X : ℝ)) ^ (2 * A + 6)) =
            (Cpp + 20) * (X : ℝ) / (Real.log (X : ℝ)) ^ (2 * A + 6) := by ring
        linarith only [hpp_crush, hmul, hrew, hrew2]
      have hcomb : (Cbv + 6400 * Cth) * (2 : ℝ) ^ (A + 4) * (n : ℝ) / (Real.log (X : ℝ)) ^ (A + 2) +
          2 * (Cpp + 20) * (n : ℝ) / (Real.log (X : ℝ)) ^ (A + 2) =
          MΔ * (n : ℝ) / (Real.log (X : ℝ)) ^ (A + 2) := by dsimp only [MΔ]; ring
      linarith only [h1, hpp_n, hcomb]
    -- Bound tail sum over d via extracted helper
    have hpart_tail : ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
        |((gPiCong X d a : ℝ) - 4 * (gPi X : ℝ) / (gPhi d : ℝ)) -
         ((gPiCong N1 d a : ℝ) - 4 * (gPi N1 : ℝ) / (gPhi d : ℝ))| ≤
        10 * MΔ * (X : ℝ) / (Real.log (X : ℝ)) ^ A :=
      bv_primeBall_tail_bound hA hMΔ_pos hN1_ge8 hN1_ltX hlogX_ge4 hlogN1_ge a hDelta_clean
    -- Combine small and tail parts
    have htri_tot : ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
        |(gPiCong X d a : ℝ) - 4 * (gPi X : ℝ) / (gPhi d : ℝ)| ≤
        (∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
          ((gPiCong N1 d a : ℝ) + 4 * (gPi N1 : ℝ) / (gPhi d : ℝ))) +
        ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
          |((gPiCong X d a : ℝ) - 4 * (gPi X : ℝ) / (gPhi d : ℝ)) -
           ((gPiCong N1 d a : ℝ) - 4 * (gPi N1 : ℝ) / (gPhi d : ℝ))| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun d _ => ?_
      have h1 : |(gPiCong N1 d a : ℝ) - 4 * (gPi N1 : ℝ) / (gPhi d : ℝ)| ≤
          (gPiCong N1 d a : ℝ) + 4 * (gPi N1 : ℝ) / (gPhi d : ℝ) := by
        have ha : (0 : ℝ) ≤ (gPiCong N1 d a : ℝ) := Nat.cast_nonneg _
        have hb : (0 : ℝ) ≤ 4 * (gPi N1 : ℝ) / (gPhi d : ℝ) := by positivity
        rw [abs_le]; constructor <;> linarith only [ha, hb]
      have h2 := abs_add_le ((gPiCong N1 d a : ℝ) - 4 * (gPi N1 : ℝ) / (gPhi d : ℝ))
        (((gPiCong X d a : ℝ) - 4 * (gPi X : ℝ) / (gPhi d : ℝ)) -
         ((gPiCong N1 d a : ℝ) - 4 * (gPi N1 : ℝ) / (gPhi d : ℝ)))
      have hrew : ((gPiCong N1 d a : ℝ) - 4 * (gPi N1 : ℝ) / (gPhi d : ℝ)) +
          (((gPiCong X d a : ℝ) - 4 * (gPi X : ℝ) / (gPhi d : ℝ)) -
           ((gPiCong N1 d a : ℝ) - 4 * (gPi N1 : ℝ) / (gPhi d : ℝ))) =
          (gPiCong X d a : ℝ) - 4 * (gPi X : ℝ) / (gPhi d : ℝ) := by ring
      rw [hrew] at h2
      linarith only [h1, h2]
    have hC_ge : 2 * 10 ^ 5 + 10 * MΔ ≤ Cbig := by
      have h2pow : (2 : ℝ) ^ (A + 4) ≤ (2 : ℝ) ^ (A + 6) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (A + 6) :=
        Real.one_le_rpow (by norm_num) (by linarith only [hA])
      have hM_le : MΔ ≤ (6400 * (Cbv + Cth + Cpp + 1)) * (2 : ℝ) ^ (A + 6) := by
        dsimp only [MΔ]
        have h1 : (Cbv + 6400 * Cth) * (2 : ℝ) ^ (A + 4) ≤ 6400 * (Cbv + Cth) * (2 : ℝ) ^ (A + 6) := by
          have : (Cbv + 6400 * Cth) * (2 : ℝ) ^ (A + 4) ≤ (Cbv + 6400 * Cth) * (2 : ℝ) ^ (A + 6) :=
            mul_le_mul_of_nonneg_left h2pow (by positivity)
          nlinarith only [this, hCbv, hCth, h2ge1]
        have h2 : 2 * (Cpp + 20) ≤ 6400 * (Cpp + 1) * (2 : ℝ) ^ (A + 6) := by
          nlinarith only [hCpp, h2ge1]
        linarith only [h1, h2]
      dsimp only [Cbig]
      nlinarith only [hM_le, h2ge1, hCbv, hCth, hCpp]
    have hCb : Cbig ≤ max Csmall Cbig := le_max_right _ _
    have hcomb : 2 * 10 ^ 5 * (X : ℝ) / (Real.log (X : ℝ)) ^ A +
        10 * MΔ * (X : ℝ) / (Real.log (X : ℝ)) ^ A =
        (2 * 10 ^ 5 + 10 * MΔ) * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by ring
    calc ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
          |(gPiCong X d a : ℝ) - 4 * (gPi X : ℝ) / (gPhi d : ℝ)|
        ≤ (2 * 10 ^ 5 + 10 * MΔ) * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
          linarith only [htri_tot, hpart_small, hpart_tail, hcomb]
      _ ≤ Cbig * (X : ℝ) / (Real.log (X : ℝ)) ^ A :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge hXpos.le) (Real.rpow_nonneg hlogX_pos.le A)
      _ ≤ max Csmall Cbig * (X : ℝ) / (Real.log (X : ℝ)) ^ A :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCb hXpos.le) (Real.rpow_nonneg hlogX_pos.le A)

/-! ### Section 5: Chen Bilinear Bombieri–Vinogradov Theorem -/

/-- A primary Gaussian integer `m = primary (q₂ * q₃)` is a Chen biprime of lower threshold `y`
if `q₂, q₃` are primary primes with `y ≤ gnorm q₂ ≤ gnorm q₃`. -/
def IsChenBimodule (y : ℕ) (m : GaussianInt) : Prop :=
  IsPrimary m ∧ ∃ q₂ q₃ : GaussianInt,
    IsPrimaryPrime q₂ ∧ IsPrimaryPrime q₃ ∧
    y ≤ gnorm q₂ ∧ gnorm q₂ ≤ gnorm q₃ ∧ m = primary (q₂ * q₃)

/-- Count of Chen triples `(u, m, k)` with `IsChenBimodule y m`, `IsPrimaryPrime k`,
`z ≤ gnorm k < y`, `gnorm m * gnorm k ≤ X`, and `d ∣ a - u * m * k`. -/
def gChenBilinCount (X z y : ℕ) (d a : GaussianInt) : ℕ :=
  (((gUnits ×ˢ gPrimaryBall X) ×ˢ gPrimaryBall y).filter (fun t =>
    IsChenBimodule y t.1.2 ∧ IsPrimaryPrime t.2 ∧ z ≤ gnorm t.2 ∧ gnorm t.2 < y ∧
    gnorm t.1.2 * gnorm t.2 ≤ X ∧ d ∣ a - t.1.1 * t.1.2 * t.2)).card

/-- Total count of Chen triples `(u, m, k)` without congruence restriction. -/
def gChenBilinTotal (X z y : ℕ) : ℕ :=
  4 * ((gPrimaryBall X ×ˢ gPrimaryBall y).filter (fun t =>
    IsChenBimodule y t.1 ∧ IsPrimaryPrime t.2 ∧ z ≤ gnorm t.2 ∧ gnorm t.2 < y ∧
    gnorm t.1 * gnorm t.2 ≤ X)).card

/-- Bilinear Bombieri–Vinogradov theorem for Chen's triple-prime set `B̃`. -/
theorem gaussian_bv_chen_bilinear (A : ℝ) (hA : 0 < A) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ Q : ℕ, 1 ≤ Q → Q ≤ X → (Q : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ B →
        ∀ z y : ℕ, (X : ℝ) ^ (1 / 10 : ℝ) ≤ (z : ℝ) → (y : ℝ) ≤ (X : ℝ) ^ (9 / 10 : ℝ) →
          ∀ a : GaussianInt,
            ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
              |(gChenBilinCount X z y d a : ℝ) - (gChenBilinTotal X z y : ℝ) / (gPhi d : ℝ)| ≤
              C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  let B : ℝ := 5 * A + 700
  obtain ⟨Csw, hCsw1, hsw⟩ := gaussian_sw_primaryPrimes_uniform (10 * A + 1400) B (1 / 10)
    (by linarith only [hA]) (by dsimp only [B]; linarith only [hA]) (by norm_num) (by norm_num)
  obtain ⟨Cbil, hCbil, hbil⟩ := gaussian_bilinear_bv A (1 / 10) 1 1 (2 * Csw)
    hA (by norm_num) (by norm_num) le_rfl le_rfl (by linarith only [hCsw1])
  have hev1 := OAI.LargePrimeGaps.eventually_log_rpow_le_rpow (A + 6) (by norm_num : (0 : ℝ) < 1 / 10)
  have hev2 : ∀ᶠ x : ℝ in atTop, Real.exp 2 ≤ x := eventually_ge_atTop _
  have hev := hev1.and hev2
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X0, hX0⟩ := hev
  let N0 : ℕ := max 16 ⌈X0⌉₊
  let Csmall : ℝ := 10 ^ 6 * (N0 : ℝ) ^ 3 * (Real.log (N0 : ℝ)) ^ A + 1
  let Cbig : ℝ := Cbil + 10 ^ 9
  refine ⟨B, max Csmall Cbig, by dsimp only [B]; linarith only [hA],
    lt_of_lt_of_le (by dsimp only [Cbig]; positivity) (le_max_right _ _), ?_⟩
  intro X hX Q hQ hQX hQ_le z y hz_ge hy_le a
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  by_cases hzy : y ≤ z
  · -- Empty range: z ≤ gnorm k < y is impossible, so both counts are 0
    have h0 : ∀ d : GaussianInt, gChenBilinCount X z y d a = 0 ∧ gChenBilinTotal X z y = 0 := by
      intro d
      constructor
      · unfold gChenBilinCount
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro t _ h; omega
      · unfold gChenBilinTotal
        have : ((gPrimaryBall X ×ˢ gPrimaryBall y).filter (fun t =>
            IsChenBimodule y t.1 ∧ IsPrimaryPrime t.2 ∧ z ≤ gnorm t.2 ∧ gnorm t.2 < y ∧
            gnorm t.1 * gnorm t.2 ≤ X)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro t _ h; omega
        rw [this, mul_zero]
    have hsum0 : ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
        |(gChenBilinCount X z y d a : ℝ) - (gChenBilinTotal X z y : ℝ) / (gPhi d : ℝ)| = 0 := by
      refine Finset.sum_eq_zero fun d _ => ?_
      rw [(h0 d).1, (h0 d).2]; simp
    rw [hsum0]
    have hCpos : 0 < max Csmall Cbig :=
      lt_of_lt_of_le (by dsimp only [Cbig]; positivity) (le_max_right _ _)
    positivity
  push_neg at hzy
  have hz1 : 1 ≤ z := by
    have h1 : (1 : ℝ) ≤ (z : ℝ) := (Real.one_le_rpow hX1 (by norm_num)).trans hz_ge
    exact_mod_cast h1
  have hy_leX : y ≤ X := by
    have h1 : (X : ℝ) ^ (9 / 10 : ℝ) ≤ (X : ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (9 / 10 : ℝ) ≤ 1)
    exact_mod_cast (hy_le.trans h1)
  have hXz_le : ((X / z : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 - (1 / 10 : ℝ)) := by
    have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
    have h1 : ((X / z : ℕ) : ℝ) ≤ (X : ℝ) / (z : ℝ) := by
      rw [le_div_iff₀ hz_pos]; exact_mod_cast Nat.div_mul_le_self X z
    have h2 : (X : ℝ) / (X : ℝ) ^ (1 / 10 : ℝ) = (X : ℝ) ^ (1 - (1 / 10 : ℝ)) := by
      rw [Real.rpow_sub hXpos, Real.rpow_one]
    exact h1.trans ((div_le_div_of_nonneg_left hXpos.le (by positivity) hz_ge).trans_eq h2)
  -- Express gChenBilinCount as (gBilinearCongSum X (X / z) y α β d a).re
  let α : GaussianInt → ℂ := fun m => if IsChenBimodule y m then (1 : ℂ) else 0
  let β : GaussianInt → ℂ := fun k => if IsPrimaryPrime k ∧ z ≤ gnorm k ∧ gnorm k < y then (1 : ℂ) else 0
  have hcong_eq : ∀ d : GaussianInt,
      (gChenBilinCount X z y d a : ℝ) = (gBilinearCongSum X (X / z) y α β d a).re := by
    intro d
    unfold gBilinearCongSum gChenBilinCount
    rw [Complex.re_sum]
    have hinner : ∀ u ∈ gUnits,
        (∑ m ∈ gPrimaryBall (X / z),
          ∑ k ∈ (gPrimaryBall y).filter (fun k => gnorm m * gnorm k ≤ X ∧ gModMk d (u * m * k) = gModMk d a),
            α m * β k).re =
        ∑ m ∈ gPrimaryBall (X / z), ∑ k ∈ gPrimaryBall y,
          if IsChenBimodule y m ∧ IsPrimaryPrime k ∧ z ≤ gnorm k ∧ gnorm k < y ∧
            gnorm m * gnorm k ≤ X ∧ d ∣ a - u * m * k then (1 : ℝ) else 0 := by
      intro u _
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Complex.re_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hmod : gModMk d (u * m * k) = gModMk d a ↔ d ∣ a - u * m * k := by
        rw [gModMk_eq_iff, dvd_sub_comm]
      dsimp only [α, β]
      simp only [hmod]
      by_cases h1 : IsChenBimodule y m <;> by_cases h2 : IsPrimaryPrime k ∧ z ≤ gnorm k ∧ gnorm k < y <;>
        by_cases h3 : gnorm m * gnorm k ≤ X <;> by_cases h4 : d ∣ a - u * m * k <;>
        simp [h1, h2, h3, h4]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_filter]
    have hfilt : ((gUnits ×ˢ gPrimaryBall X) ×ˢ gPrimaryBall y).filter (fun t =>
        IsChenBimodule y t.1.2 ∧ IsPrimaryPrime t.2 ∧ z ≤ gnorm t.2 ∧ gnorm t.2 < y ∧
        gnorm t.1.2 * gnorm t.2 ≤ X ∧ d ∣ a - t.1.1 * t.1.2 * t.2) =
        ((gUnits ×ˢ gPrimaryBall (X / z)) ×ˢ gPrimaryBall y).filter (fun t =>
        IsChenBimodule y t.1.2 ∧ IsPrimaryPrime t.2 ∧ z ≤ gnorm t.2 ∧ gnorm t.2 < y ∧
        gnorm t.1.2 * gnorm t.2 ≤ X ∧ d ∣ a - t.1.1 * t.1.2 * t.2) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_product, mem_gPrimaryBall]
      constructor
      · rintro ⟨⟨⟨hu, hmp, _⟩, hkb⟩, hcb, hkp, hzk, hky, hmkX, hdvd⟩
        have hm_le : gnorm t.1.2 ≤ X / z := by
          rw [Nat.le_div_iff_mul_le (by omega : 0 < z)]
          exact (Nat.mul_le_mul_left _ hzk).trans hmkX
        exact ⟨⟨⟨hu, hmp, hm_le⟩, hkb⟩, hcb, hkp, hzk, hky, hmkX, hdvd⟩
      · rintro ⟨⟨⟨hu, hmp, hm_le⟩, hkb⟩, hcb, hkp, hzk, hky, hmkX, hdvd⟩
        exact ⟨⟨⟨hu, hmp, le_trans hm_le (Nat.div_le_self X z)⟩, hkb⟩, hcb, hkp, hzk, hky, hmkX, hdvd⟩
    rw [hfilt]; simp
  -- Apply gaussian_bilinear_bv to α, β
  have hbil_main : ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
      ‖gBilinearCongSum X (X / z) y α β d a - gBilinearMainSum X (X / z) y α β d‖ ≤
      Cbil * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
    refine hbil X hX Q hQ hQX hQ_le (X / z) y hXz_le
      (by rwa [show (1 : ℝ) - 1 / 10 = 9 / 10 by norm_num] : (y : ℝ) ≤ (X : ℝ) ^ (1 - (1 / 10 : ℝ)))
      α β ?_ ?_ ?_ ?_ a
    · intro m hm
      dsimp only [α]
      have hm0 := isPrimary_ne_zero (mem_gPrimaryBall.1 hm).1
      have htau1 : (1 : ℝ) ≤ (gTau m : ℝ) := by
        exact_mod_cast (Finset.card_pos.2 ⟨1, mem_gDivisors.2 ⟨hm0, isPrimary_one, one_dvd m⟩⟩ : 1 ≤ gTau m)
      split_ifs
      · rw [norm_one, one_mul]; exact htau1
      · rw [norm_zero]; positivity
    · intro k _
      dsimp only [β]
      split_ifs
      · rw [norm_one, one_mul]; linarith only [hlogX_pos]
      · rw [norm_zero]; positivity
    · intro T hTy c hcp _ hc_le χ hprim he hχ
      let T' : ℕ := min T (y - 1)
      by_cases hTz : T' < z
      · have hzero : ∑ k ∈ gPrimaryBall T, β k * gCharEval χ k = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hkT := (mem_gPrimaryBall.1 hk).2
          have hnot : ¬ (IsPrimaryPrime k ∧ z ≤ gnorm k ∧ gnorm k < y) := by
            rintro ⟨_, h1, h2⟩; dsimp only [T'] at hTz; omega
          simp [β, hnot]
        rw [hzero, norm_zero]; positivity
      · push_neg at hTz
        have hsub : gPrimaryPrimes (z - 1) ⊆ gPrimaryPrimes T' := fun k hk =>
          mem_gPrimaryPrimes.2 ⟨(mem_gPrimaryPrimes.1 hk).1, by have := (mem_gPrimaryPrimes.1 hk).2; omega⟩
        have hrew : ∑ k ∈ gPrimaryBall T, β k * gCharEval χ k =
            (∑ k ∈ gPrimaryPrimes T', gCharEval χ k) - (∑ k ∈ gPrimaryPrimes (z - 1), gCharEval χ k) := by
          rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
          have hfilt : (gPrimaryBall T).filter (fun k => IsPrimaryPrime k ∧ z ≤ gnorm k ∧ gnorm k < y) =
              gPrimaryPrimes T' \ gPrimaryPrimes (z - 1) := by
            ext k; simp only [Finset.mem_filter, Finset.mem_sdiff, mem_gPrimaryBall, mem_gPrimaryPrimes]
            constructor
            · rintro ⟨⟨_, hkT⟩, hkp, hzk, hky⟩
              exact ⟨⟨hkp, by dsimp only [T']; omega⟩, fun h => by omega⟩
            · rintro ⟨⟨hkp, hkT'⟩, hnot⟩
              refine ⟨⟨hkp.1, le_trans hkT' (min_le_left _ _)⟩, hkp, ?_, ?_⟩
              · by_contra hlt; exact hnot ⟨hkp, by omega⟩
              · have := le_trans hkT' (min_le_right T (y - 1)); omega
          rw [← hfilt, Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ => by dsimp only [β]; split_ifs <;> simp
        rw [hrew]
        have hT'_leX : T' ≤ X := le_trans (min_le_left _ _) (le_trans hTy hy_leX)
        have hz1_leX : z - 1 ≤ X := le_trans (by omega) hT'_leX
        have hb1 := hsw X hX T' hT'_leX c hcp hc_le χ hprim he hχ
        have hb2 := hsw X hX (z - 1) hz1_leX c hcp hc_le χ hprim he hχ
        have hT'_leT : (T' : ℝ) ≤ (T : ℝ) := by exact_mod_cast min_le_left T (y - 1)
        have hz1_leT : ((z - 1 : ℕ) : ℝ) ≤ (T : ℝ) := by
          have : z - 1 ≤ T := le_trans (by omega : z - 1 ≤ T') (min_le_left _ _)
          exact_mod_cast this
        have h1 : Csw * (T' : ℝ) / (Real.log (X : ℝ)) ^ (10 * A + 1400) ≤
            Csw * (T : ℝ) / (Real.log (X : ℝ)) ^ (10 * A + 1400) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hT'_leT (by positivity)) (by positivity)
        have h2 : Csw * ((z - 1 : ℕ) : ℝ) / (Real.log (X : ℝ)) ^ (10 * A + 1400) ≤
            Csw * (T : ℝ) / (Real.log (X : ℝ)) ^ (10 * A + 1400) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz1_leT (by positivity)) (by positivity)
        have htri := norm_sub_le (∑ k ∈ gPrimaryPrimes T', gCharEval χ k)
          (∑ k ∈ gPrimaryPrimes (z - 1), gCharEval χ k)
        have hcomb : (Csw * (T : ℝ) / (Real.log (X : ℝ)) ^ (10 * A + 1400) +
            Csw * (X : ℝ) ^ ((1 / 10 : ℝ) / 2) * (Real.log (X : ℝ) + 1)) +
            (Csw * (T : ℝ) / (Real.log (X : ℝ)) ^ (10 * A + 1400) +
            Csw * (X : ℝ) ^ ((1 / 10 : ℝ) / 2) * (Real.log (X : ℝ) + 1)) =
            2 * Csw * (T : ℝ) / (Real.log (X : ℝ)) ^ (10 * A + 1400) +
            2 * Csw * (X : ℝ) ^ ((1 / 10 : ℝ) / 2) * (Real.log (X : ℝ) + 1) := by ring
        linarith only [htri, hb1, hb2, h1, h2, hcomb]
    · -- Multiplicative shift for primary primes: if primary (h * k') is prime and gnorm h ≥ 2, then k' = 1!
      intro h hhp hh2 T _ c hcp _ _ χ _ _ _
      have hsub : (gPrimaryBall (T / gnorm h)).filter (fun k' => β (primary (h * k')) ≠ 0) ⊆ {1} := by
        intro k' hk'
        rcases Finset.mem_filter.1 hk' with ⟨hk'b, hne⟩
        have hk'p := (mem_gPrimaryBall.1 hk'b).1
        have hpr : IsPrimaryPrime (primary (h * k')) := by
          dsimp only [β] at hne
          by_contra hnot
          apply hne
          have : ¬ (IsPrimaryPrime (primary (h * k')) ∧ z ≤ gnorm (primary (h * k')) ∧
              gnorm (primary (h * k')) < y) := fun hx => hnot hx.1
          simp [this]
        have hmul_pr : Prime (h * k') := prime_primary_iff.1 hpr.2
        have hirr : Irreducible (h * k') := hmul_pr.irreducible
        have hnotu : ¬ IsUnit h := by rw [isUnit_iff_gnorm_eq_one]; omega
        have hk'u : IsUnit k' := (hirr.isUnit_or_isUnit rfl).resolve_left hnotu
        have hk'1 : k' = 1 := primary_unique hk'p isPrimary_one (associated_one_iff_isUnit.2 hk'u)
        exact Finset.mem_singleton.2 hk'1
      have hcard_le1 : ((gPrimaryBall (T / gnorm h)).filter (fun k' => β (primary (h * k')) ≠ 0)).card ≤ 1 :=
        (Finset.card_le_card hsub).trans (by simp)
      calc ‖∑ k' ∈ gPrimaryBall (T / gnorm h), β (primary (h * k')) * gCharEval χ k'‖
          ≤ ∑ k' ∈ gPrimaryBall (T / gnorm h), ‖β (primary (h * k')) * gCharEval χ k'‖ := norm_sum_le _ _
        _ = ∑ k' ∈ (gPrimaryBall (T / gnorm h)).filter (fun k' => β (primary (h * k')) ≠ 0),
              ‖β (primary (h * k')) * gCharEval χ k'‖ := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun k' hk' hnot => ?_
            have h0 : β (primary (h * k')) = 0 := by
              by_contra hne; exact hnot (Finset.mem_filter.2 ⟨hk', hne⟩)
            simp [h0]
        _ ≤ ∑ _k' ∈ (gPrimaryBall (T / gnorm h)).filter (fun k' => β (primary (h * k')) ≠ 0), (1 : ℝ) := by
            refine Finset.sum_le_sum fun k' _ => ?_
            rw [norm_mul]
            have h1 : ‖β (primary (h * k'))‖ ≤ 1 := by dsimp only [β]; split_ifs <;> simp
            have h2 := norm_gCharEval_le_one (isPrimary_ne_zero hcp) χ k'
            calc ‖β (primary (h * k'))‖ * ‖gCharEval χ k'‖ ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
              _ = 1 := one_mul 1
        _ = (((gPrimaryBall (T / gnorm h)).filter (fun k' => β (primary (h * k')) ≠ 0)).card : ℝ) := by simp
        _ ≤ 1 := by exact_mod_cast hcard_le1
        _ ≤ 1 * (Real.log (X : ℝ) + 1) ^ 2 := by nlinarith only [hlogX_pos]
  -- Non-coprime defect between (gBilinearMainSum X (X / z) y α β d).re and (gChenBilinTotal X z y : ℝ) / gPhi d
  have hnc_per_d : ∀ d ∈ gPrimaryBall Q,
      |(gBilinearMainSum X (X / z) y α β d).re - (gChenBilinTotal X z y : ℝ) / (gPhi d : ℝ)| ≤
        (4 / (gPhi d : ℝ)) * (2 * Real.log ((X : ℝ) + 1)) * (420 * ((X : ℝ) / (z : ℝ)) * (Real.log (X : ℝ) + 1)) := by
    intro d hd
    have hdp := (mem_gPrimaryBall.1 hd).1
    have hd0 := isPrimary_ne_zero hdp
    have hdX : gnorm d ≤ X := le_trans (mem_gPrimaryBall.1 hd).2 hQX
    -- Rewrite both terms as (4 / gPhi d) * cardinalities of subsets of P = (gPrimaryBall (X/z) ×ˢ gPrimaryBall y).filter ...
    let P := (gPrimaryBall (X / z) ×ˢ gPrimaryBall y).filter (fun t =>
      IsChenBimodule y t.1 ∧ IsPrimaryPrime t.2 ∧ z ≤ gnorm t.2 ∧ gnorm t.2 < y ∧ gnorm t.1 * gnorm t.2 ≤ X)
    have hP_tot : (gChenBilinTotal X z y : ℝ) / (gPhi d : ℝ) = (4 / (gPhi d : ℝ)) * (P.card : ℝ) := by
      have hP_eq : ((gPrimaryBall X ×ˢ gPrimaryBall y).filter (fun t =>
          IsChenBimodule y t.1 ∧ IsPrimaryPrime t.2 ∧ z ≤ gnorm t.2 ∧ gnorm t.2 < y ∧ gnorm t.1 * gnorm t.2 ≤ X)) = P := by
        ext t; simp only [P, Finset.mem_filter, Finset.mem_product, mem_gPrimaryBall]
        constructor
        · rintro ⟨⟨⟨hmp, _⟩, hkb⟩, hcb, hkp, hzk, hky, hmkX⟩
          have hm_le : gnorm t.1 ≤ X / z := by
            rw [Nat.le_div_iff_mul_le (by omega : 0 < z)]; exact (Nat.mul_le_mul_left _ hzk).trans hmkX
          exact ⟨⟨⟨hmp, hm_le⟩, hkb⟩, hcb, hkp, hzk, hky, hmkX⟩
        · rintro ⟨⟨⟨hmp, hm_le⟩, hkb⟩, hcb, hkp, hzk, hky, hmkX⟩
          exact ⟨⟨⟨hmp, le_trans hm_le (Nat.div_le_self X z)⟩, hkb⟩, hcb, hkp, hzk, hky, hmkX⟩
      unfold gChenBilinTotal
      rw [hP_eq]; push_cast; ring
    have hP_main : (gBilinearMainSum X (X / z) y α β d).re =
        (4 / (gPhi d : ℝ)) * ((P.filter (fun t => IsCoprime (t.1 * t.2) d)).card : ℝ) := by
      unfold gBilinearMainSum
      have hcast : (4 / (gPhi d : ℂ)) = ((4 / (gPhi d : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.re_ofReal_mul]
      congr 1
      rw [Complex.re_sum]
      have hinner : ∀ m ∈ gPrimaryBall (X / z),
          (∑ k ∈ (gPrimaryBall y).filter (fun k => gnorm m * gnorm k ≤ X ∧ IsCoprime (m * k) d), α m * β k).re =
          ∑ k ∈ gPrimaryBall y,
            if IsChenBimodule y m ∧ IsPrimaryPrime k ∧ z ≤ gnorm k ∧ gnorm k < y ∧
              gnorm m * gnorm k ≤ X ∧ IsCoprime (m * k) d then (1 : ℝ) else 0 := by
        intro m _
        rw [Complex.re_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [α, β]
        by_cases h1 : IsChenBimodule y m <;> by_cases h2 : IsPrimaryPrime k ∧ z ≤ gnorm k ∧ gnorm k < y <;>
          by_cases h3 : gnorm m * gnorm k ≤ X <;> by_cases h4 : IsCoprime (m * k) d <;>
          simp [h1, h2, h3, h4]
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_product', ← Finset.sum_filter]
      have hfilt : (gPrimaryBall (X / z) ×ˢ gPrimaryBall y).filter (fun t =>
          IsChenBimodule y t.1 ∧ IsPrimaryPrime t.2 ∧ z ≤ gnorm t.2 ∧ gnorm t.2 < y ∧
          gnorm t.1 * gnorm t.2 ≤ X ∧ IsCoprime (t.1 * t.2) d) =
          P.filter (fun t => IsCoprime (t.1 * t.2) d) := by
        ext t; simp only [P, Finset.mem_filter]; tauto
      rw [hfilt]; simp
    have hdiff_card : (P.card : ℝ) - ((P.filter (fun t => IsCoprime (t.1 * t.2) d)).card : ℝ) =
        ((P.filter (fun t => ¬ IsCoprime (t.1 * t.2) d)).card : ℝ) := by
      have h := Finset.card_filter_add_card_filter_not (s := P) (p := fun t => IsCoprime (t.1 * t.2) d)
      have hc : ((P.filter (fun t => IsCoprime (t.1 * t.2) d)).card : ℝ) +
          ((P.filter (fun t => ¬ IsCoprime (t.1 * t.2) d)).card : ℝ) = (P.card : ℝ) := by exact_mod_cast h
      linarith only [hc]
    rw [hP_main, hP_tot, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 / (gPhi d : ℝ)),
      abs_sub_comm, hdiff_card, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc (4 / (gPhi d : ℝ))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    -- Every t = (m, k) ∈ P with ¬ IsCoprime (m * k) d has some p ∈ gPrimeFactors d with z ≤ gnorm p and (p ∣ m ∨ p = k)
    let badP := (gPrimeFactors d).filter (fun p => z ≤ gnorm p)
    have hsub_union : P.filter (fun t => ¬ IsCoprime (t.1 * t.2) d) ⊆
        badP.biUnion (fun p => P.filter (fun t => p ∣ t.1 ∨ p = t.2)) := by
      intro t ht
      rcases Finset.mem_filter.1 ht with ⟨htP, hnc⟩
      rcases Finset.mem_filter.1 htP with ⟨hpr, hcb, hkp, hzk, _, _⟩
      have hm0 := isPrimary_ne_zero hcb.1
      have hk0 := isPrimary_ne_zero hkp.1
      -- Extract a common primary prime factor p of m * k and d
      have hex : ∃ p ∈ gPrimeFactors d, p ∣ t.1 * t.2 := by
        by_contra hnone
        push_neg at hnone
        apply hnc
        rw [← gCoprime_iff_isCoprime (mul_ne_zero hm0 hk0) hd0]
        refine ⟨mul_ne_zero hm0 hk0, hd0, Finset.disjoint_left.2 fun p hpmk hpd => ?_⟩
        exact hnone p hpd (mem_gPrimeFactors.1 hpmk).2.2
      obtain ⟨p, hpd, hpmk⟩ := hex
      have hpp := (mem_gPrimeFactors.1 hpd).2.1
      have hdiv_or : p ∣ t.1 ∨ p ∣ t.2 := hpp.2.dvd_or_dvd hpmk
      rcases hdiv_or with hpm | hpk
      · rcases hcb.2 with ⟨q2, q3, hq2, hq3, hq2y, hq23, hmeq⟩
        have hpm' : p ∣ q2 * q3 := by
          rw [hmeq, (primary_associated _).dvd_iff_dvd_right] at hpm; exact hpm
        have hzp : z ≤ gnorm p := by
          rcases hpp.2.dvd_or_dvd hpm' with hpq2 | hpq3
          · have hass : Associated p q2 := assoc_of_prime_dvd_prime hpp.2 hq2.2 hpq2
            have heq : p = q2 := primary_unique hpp.1 hq2.1 hass
            rw [heq]; omega
          · have hass : Associated p q3 := assoc_of_prime_dvd_prime hpp.2 hq3.2 hpq3
            have heq : p = q3 := primary_unique hpp.1 hq3.1 hass
            rw [heq]; omega
        exact Finset.mem_biUnion.2 ⟨p, Finset.mem_filter.2 ⟨hpd, hzp⟩, Finset.mem_filter.2 ⟨htP, Or.inl hpm⟩⟩
      · have hass : Associated p t.2 := assoc_of_prime_dvd_prime hpp.2 hkp.2 hpk
        have heq : p = t.2 := primary_unique hpp.1 hkp.1 hass
        exact Finset.mem_biUnion.2 ⟨p, Finset.mem_filter.2 ⟨hpd, by rw [heq]; exact hzk⟩,
          Finset.mem_filter.2 ⟨htP, Or.inr heq⟩⟩
    have hcard_badP : (badP.card : ℝ) ≤ 2 * Real.log ((X : ℝ) + 1) := by
      have h2pow : 2 ^ (gPrimeFactors d).card ≤ gnorm d := by
        have h1 : ∏ p ∈ gPrimeFactors d, 2 ≤ ∏ p ∈ gPrimeFactors d, gnorm p ^ gVal d p := by
          refine Finset.prod_le_prod' fun p hp => ?_
          have hpp := (mem_gPrimeFactors.1 hp).2.1
          have hp2 := gnorm_prime_ge_two hpp.2
          have hv : 1 ≤ gVal d p := (gVal_pos_iff hd0 hpp.2).2 (mem_gPrimeFactors.1 hp).2.2
          calc 2 ≤ gnorm p := hp2
            _ = gnorm p ^ 1 := (pow_one _).symm
            _ ≤ gnorm p ^ gVal d p := Nat.pow_le_pow_right (by omega) hv
        rw [Finset.prod_const, ← gnorm_eq_prod_gPrimeFactors hd0] at h1
        exact h1
      have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have h := Real.exp_one_lt_d9
        have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
          nlinarith only [h, hsq, Real.exp_pos (1 / 2 : ℝ)]
        have hlog := Real.log_le_log (Real.exp_pos _) h2
        rwa [Real.log_exp] at hlog
      have h2leX : (2 : ℝ) ^ (gPrimeFactors d).card ≤ (X : ℝ) + 1 := by
        have h1 : (2 : ℕ) ^ (gPrimeFactors d).card ≤ X + 1 := le_trans h2pow (by omega)
        exact_mod_cast h1
      have hlog := Real.log_le_log (by positivity) h2leX
      rw [Real.log_pow] at hlog
      have hsub : (badP.card : ℝ) ≤ ((gPrimeFactors d).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      nlinarith only [hlog2_ge, hlog, hsub]
    have hper_p : ∀ p ∈ badP,
        ((P.filter (fun t => p ∣ t.1 ∨ p = t.2)).card : ℝ) ≤
          420 * ((X : ℝ) / (z : ℝ)) * (Real.log (X : ℝ) + 1) := by
      intro p hp
      rcases Finset.mem_filter.1 hp with ⟨hpd, hzp⟩
      have hpp := (mem_gPrimeFactors.1 hpd).2.1
      have hp0 := isPrimary_ne_zero hpp.1
      have hp_pos : (0 : ℝ) < (gnorm p : ℝ) := by exact_mod_cast (gnorm_pos_iff p).2 hp0
      have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
      have h1 : ((P.filter (fun t => p = t.2)).card : ℝ) ≤ 20 * ((X : ℝ) / (z : ℝ)) := by
        have hinj : (P.filter (fun t => p = t.2)).card ≤ (gPrimaryBall (X / gnorm p)).card := by
          refine Finset.card_le_card_of_injOn Prod.fst (fun t ht => ?_) (fun t1 ht1 t2 ht2 hfst => ?_)
          · rcases Finset.mem_filter.1 ht with ⟨htP, hpeq⟩
            rcases Finset.mem_filter.1 htP with ⟨hpr, _, _, _, _, hmkX⟩
            have hmp := (mem_gPrimaryBall.1 (Finset.mem_product.1 hpr).1).1
            refine mem_gPrimaryBall.2 ⟨hmp, ?_⟩
            rw [Nat.le_div_iff_mul_le ((gnorm_pos_iff p).2 hp0), hpeq]
            exact hmkX
          · have hs1 := (Finset.mem_filter.1 ht1).2
            have hs2 := (Finset.mem_filter.1 ht2).2
            exact Prod.ext hfst (hs1.symm.trans hs2)
        have hle : ((gPrimaryBall (X / gnorm p)).card : ℝ) ≤ 20 * ((X : ℝ) / (z : ℝ)) := by
          by_cases h0 : X / gnorm p = 0
          · have hempty : gPrimaryBall 0 = ∅ := by
              ext m; simp only [mem_gPrimaryBall, Finset.notMem_empty, iff_false]
              rintro ⟨hmp, hm0⟩; have := (gnorm_pos_iff m).2 (isPrimary_ne_zero hmp); omega
            rw [h0, hempty, Finset.card_empty, Nat.cast_zero]; positivity
          · have h20 := card_gPrimaryBall_le_twenty (Nat.one_le_iff_ne_zero.2 h0)
            have hdiv : ((X / gnorm p : ℕ) : ℝ) ≤ (X : ℝ) / (z : ℝ) := by
              have ha : ((X / gnorm p : ℕ) : ℝ) ≤ (X : ℝ) / (gnorm p : ℝ) := by
                rw [le_div_iff₀ hp_pos]; exact_mod_cast Nat.div_mul_le_self X (gnorm p)
              exact ha.trans (div_le_div_of_nonneg_left hXpos.le hz_pos (by exact_mod_cast hzp))
            linarith only [h20, hdiv]
        exact (by exact_mod_cast hinj : ((P.filter (fun t => p = t.2)).card : ℝ) ≤ _).trans hle
      have h2 : ((P.filter (fun t => p ∣ t.1)).card : ℝ) ≤
          400 * ((X : ℝ) / (z : ℝ)) * (Real.log (X : ℝ) + 1) := by
        -- Fiber over k ∈ gPrimaryBall X: for each k, m = primary(p * r) with r ∈ gPrimaryBall (X / (gnorm p * gnorm k))
        have hfib : ((P.filter (fun t => p ∣ t.1)).card : ℝ) =
            ∑ k ∈ gPrimaryBall X, (((P.filter (fun t => p ∣ t.1)).filter (fun t => t.2 = k)).card : ℝ) := by
          have h1' : ((P.filter (fun t => p ∣ t.1)).card : ℝ) = ∑ _t ∈ P.filter (fun t => p ∣ t.1), (1 : ℝ) := by simp
          rw [h1']; symm
          have h2' : ∑ k ∈ gPrimaryBall X,
              ∑ _t ∈ (P.filter (fun t => p ∣ t.1)).filter (fun t => t.2 = k), (1 : ℝ) =
              ∑ _t ∈ P.filter (fun t => p ∣ t.1), (1 : ℝ) := by
            refine Finset.sum_fiberwise_of_maps_to (fun t ht => ?_) _
            have hkb := (Finset.mem_product.1 (Finset.mem_filter.1 (Finset.mem_filter.1 ht).1).1).2
            exact mem_gPrimaryBall.2 ⟨(mem_gPrimaryBall.1 hkb).1, le_trans (mem_gPrimaryBall.1 hkb).2 hy_leX⟩
          simpa using h2'
        rw [hfib]
        have hper_k : ∀ k ∈ gPrimaryBall X,
            (((P.filter (fun t => p ∣ t.1)).filter (fun t => t.2 = k)).card : ℝ) ≤
              20 * ((X : ℝ) / (z : ℝ)) * ((1 : ℝ) / (gnorm k : ℝ)) := by
          intro k hk
          have hk0 := isPrimary_ne_zero (mem_gPrimaryBall.1 hk).1
          have hk_pos : (0 : ℝ) < (gnorm k : ℝ) := by exact_mod_cast (gnorm_pos_iff k).2 hk0
          have hinj : ((P.filter (fun t => p ∣ t.1)).filter (fun t => t.2 = k)).card ≤
              (gPrimaryBall (X / (gnorm p * gnorm k))).card := by
            refine Finset.card_le_card_of_injOn (fun t => primary (t.1 / p)) (fun t ht => ?_) (fun t1 ht1 t2 ht2 hq => ?_)
            · rcases Finset.mem_filter.1 ht with ⟨ht1, hkeq⟩
              rcases Finset.mem_filter.1 ht1 with ⟨htP, hpm⟩
              rcases Finset.mem_filter.1 htP with ⟨hpr, hcb, _, _, _, hmkX⟩
              have hm0 := isPrimary_ne_zero hcb.1
              have hdiv : p ∈ gDivisors t.1 := mem_gDivisors.2 ⟨hm0, hpp.1, hpm⟩
              have hqp := (mem_gDivisors.1 (cofactor_mem_gDivisors hdiv)).2.1
              refine mem_gPrimaryBall.2 ⟨hqp, ?_⟩
              rw [Nat.le_div_iff_mul_le (Nat.mul_pos ((gnorm_pos_iff p).2 hp0) ((gnorm_pos_iff k).2 hk0))]
              have hgn := gnorm_eq_mul_cofactor hdiv
              rw [← hkeq]
              calc gnorm (primary (t.1 / p)) * (gnorm p * gnorm t.2)
                  = (gnorm p * gnorm (primary (t.1 / p))) * gnorm t.2 := by ring
                _ = gnorm t.1 * gnorm t.2 := by rw [← hgn]
                _ ≤ X := hmkX
            · rcases Finset.mem_filter.1 ht1 with ⟨ht1a, hk1⟩
              rcases Finset.mem_filter.1 ht2 with ⟨ht2a, hk2⟩
              rcases Finset.mem_filter.1 ht1a with ⟨htP1, hpm1⟩
              rcases Finset.mem_filter.1 ht2a with ⟨htP2, hpm2⟩
              have hm1p := (Finset.mem_filter.1 htP1).2.1.1
              have hm2p := (Finset.mem_filter.1 htP2).2.1.1
              have h1' := primary_mul_cofactor (mem_gDivisors.2 ⟨isPrimary_ne_zero hm1p, hpp.1, hpm1⟩)
              have h2' := primary_mul_cofactor (mem_gDivisors.2 ⟨isPrimary_ne_zero hm2p, hpp.1, hpm2⟩)
              rw [primary_eq_self hm1p] at h1'; rw [primary_eq_self hm2p] at h2'
              dsimp only at hq
              rw [hq] at h1'
              exact Prod.ext (h1'.symm.trans h2') (hk1.trans hk2.symm)
          by_cases h0 : X / (gnorm p * gnorm k) = 0
          · have hempty : gPrimaryBall 0 = ∅ := by
              ext r; simp only [mem_gPrimaryBall, Finset.notMem_empty, iff_false]
              rintro ⟨hrp, hr0⟩; have := (gnorm_pos_iff r).2 (isPrimary_ne_zero hrp); omega
            have hc0 : ((P.filter (fun t => p ∣ t.1)).filter (fun t => t.2 = k)).card = 0 := by
              rw [h0, hempty, Finset.card_empty] at hinj; omega
            rw [hc0, Nat.cast_zero]; positivity
          · have h20 := card_gPrimaryBall_le_twenty (Nat.one_le_iff_ne_zero.2 h0)
            have hdiv : ((X / (gnorm p * gnorm k) : ℕ) : ℝ) ≤ ((X : ℝ) / (z : ℝ)) * ((1 : ℝ) / (gnorm k : ℝ)) := by
              have ha : ((X / (gnorm p * gnorm k) : ℕ) : ℝ) ≤ (X : ℝ) / ((gnorm p : ℝ) * (gnorm k : ℝ)) := by
                rw [le_div_iff₀ (mul_pos hp_pos hk_pos)]
                exact_mod_cast Nat.div_mul_le_self X (gnorm p * gnorm k)
              have hb : (X : ℝ) / ((gnorm p : ℝ) * (gnorm k : ℝ)) ≤ (X : ℝ) / ((z : ℝ) * (gnorm k : ℝ)) :=
                div_le_div_of_nonneg_left hXpos.le (mul_pos hz_pos hk_pos)
                  (mul_le_mul_of_nonneg_right (by exact_mod_cast hzp) hk_pos.le)
              calc ((X / (gnorm p * gnorm k) : ℕ) : ℝ) ≤ (X : ℝ) / ((z : ℝ) * (gnorm k : ℝ)) := ha.trans hb
                _ = ((X : ℝ) / (z : ℝ)) * ((1 : ℝ) / (gnorm k : ℝ)) := by ring
            have hcast : (((P.filter (fun t => p ∣ t.1)).filter (fun t => t.2 = k)).card : ℝ) ≤
                ((gPrimaryBall (X / (gnorm p * gnorm k))).card : ℝ) := by exact_mod_cast hinj
            linarith only [hcast, h20, hdiv]
        calc ∑ k ∈ gPrimaryBall X, (((P.filter (fun t => p ∣ t.1)).filter (fun t => t.2 = k)).card : ℝ)
            ≤ ∑ k ∈ gPrimaryBall X, 20 * ((X : ℝ) / (z : ℝ)) * ((1 : ℝ) / (gnorm k : ℝ)) :=
              Finset.sum_le_sum hper_k
          _ = 20 * ((X : ℝ) / (z : ℝ)) * ∑ k ∈ gPrimaryBall X, (1 : ℝ) / (gnorm k : ℝ) := by
              rw [Finset.mul_sum]
          _ ≤ 20 * ((X : ℝ) / (z : ℝ)) * (20 * (Real.log (X : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left (sum_inv_gnorm_le (by omega)) (by positivity)
          _ = 400 * ((X : ℝ) / (z : ℝ)) * (Real.log (X : ℝ) + 1) := by ring
      have hunion : (P.filter (fun t => p ∣ t.1 ∨ p = t.2)).card ≤
          (P.filter (fun t => p ∣ t.1)).card + (P.filter (fun t => p = t.2)).card := by
        have hsub' : P.filter (fun t => p ∣ t.1 ∨ p = t.2) ⊆
            P.filter (fun t => p ∣ t.1) ∪ P.filter (fun t => p = t.2) := by
          intro t ht
          rcases Finset.mem_filter.1 ht with ⟨htP, h1 | h2⟩
          · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨htP, h1⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨htP, h2⟩)
        exact (Finset.card_le_card hsub').trans (Finset.card_union_le _ _)
      have hunion' : ((P.filter (fun t => p ∣ t.1 ∨ p = t.2)).card : ℝ) ≤
          ((P.filter (fun t => p ∣ t.1)).card : ℝ) + ((P.filter (fun t => p = t.2)).card : ℝ) := by
        exact_mod_cast hunion
      have hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ) + 1 := by linarith only [hlogX_pos]
      have h1' : 20 * ((X : ℝ) / (z : ℝ)) ≤ 20 * ((X : ℝ) / (z : ℝ)) * (Real.log (X : ℝ) + 1) := by
        nlinarith only [hlog1, (by positivity : 0 ≤ (X : ℝ) / (z : ℝ))]
      linarith only [hunion', h1, h1', h2]
    have hbiU : ((P.filter (fun t => ¬ IsCoprime (t.1 * t.2) d)).card : ℝ) ≤
        ∑ p ∈ badP, ((P.filter (fun t => p ∣ t.1 ∨ p = t.2)).card : ℝ) := by
      have h1 := (Finset.card_le_card hsub_union).trans Finset.card_biUnion_le
      exact_mod_cast h1
    calc ((P.filter (fun t => ¬ IsCoprime (t.1 * t.2) d)).card : ℝ)
        ≤ ∑ p ∈ badP, ((P.filter (fun t => p ∣ t.1 ∨ p = t.2)).card : ℝ) := hbiU
      _ ≤ ∑ _p ∈ badP, (420 * ((X : ℝ) / (z : ℝ)) * (Real.log (X : ℝ) + 1)) := Finset.sum_le_sum hper_p
      _ = (badP.card : ℝ) * (420 * ((X : ℝ) / (z : ℝ)) * (Real.log (X : ℝ) + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * Real.log ((X : ℝ) + 1)) * (420 * ((X : ℝ) / (z : ℝ)) * (Real.log (X : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hcard_badP (by positivity)
  -- Now finish small X ≤ N0 vs large X > N0
  by_cases hsmall : X ≤ N0
  · have hQ_leN : Q ≤ N0 := le_trans hQX hsmall
    have hlogX_leN : Real.log (X : ℝ) ≤ Real.log (N0 : ℝ) :=
      Real.log_le_log hXpos (by exact_mod_cast hsmall)
    have htot_le : (gChenBilinTotal X z y : ℝ) ≤ 4 * (20 * (X : ℝ)) * (20 * (X : ℝ)) := by
      unfold gChenBilinTotal
      have h1 : ((gPrimaryBall X ×ˢ gPrimaryBall y).filter (fun t =>
          IsChenBimodule y t.1 ∧ IsPrimaryPrime t.2 ∧ z ≤ gnorm t.2 ∧ gnorm t.2 < y ∧
          gnorm t.1 * gnorm t.2 ≤ X)).card ≤ (gPrimaryBall X ×ˢ gPrimaryBall y).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have h2 : ((gPrimaryBall X ×ˢ gPrimaryBall y).card : ℝ) ≤ (20 * (X : ℝ)) * (20 * (X : ℝ)) := by
        rw [Finset.card_product, Nat.cast_mul]
        have ha := card_gPrimaryBall_le_twenty (by omega : 1 ≤ X)
        have hb : ((gPrimaryBall y).card : ℝ) ≤ 20 * (X : ℝ) :=
          (by exact_mod_cast Finset.card_le_card (fun k hk =>
            mem_gPrimaryBall.2 ⟨(mem_gPrimaryBall.1 hk).1, le_trans (mem_gPrimaryBall.1 hk).2 hy_leX⟩) :
            ((gPrimaryBall y).card : ℝ) ≤ ((gPrimaryBall X).card : ℝ)).trans ha
        exact mul_le_mul ha hb (Nat.cast_nonneg _) (by positivity)
      have h1' : (((gPrimaryBall X ×ˢ gPrimaryBall y).filter (fun t =>
          IsChenBimodule y t.1 ∧ IsPrimaryPrime t.2 ∧ z ≤ gnorm t.2 ∧ gnorm t.2 < y ∧
          gnorm t.1 * gnorm t.2 ≤ X)).card : ℝ) ≤ ((gPrimaryBall X ×ˢ gPrimaryBall y).card : ℝ) := by
        exact_mod_cast h1
      push_cast; linarith only [h1', h2]
    have hper : ∀ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
        |(gChenBilinCount X z y d a : ℝ) - (gChenBilinTotal X z y : ℝ) / (gPhi d : ℝ)| ≤
          3200 * (X : ℝ) ^ 2 := by
      intro d hd
      have hd0 := isPrimary_ne_zero (mem_gPrimaryBall.1 (Finset.mem_filter.1 hd).1).1
      have hphi1 : (1 : ℝ) ≤ (gPhi d : ℝ) := by exact_mod_cast gPhi_pos hd0
      have hcnt_le : (gChenBilinCount X z y d a : ℝ) ≤ 1600 * (X : ℝ) ^ 2 := by
        have h1 : gChenBilinCount X z y d a ≤
            ((gUnits ×ˢ gPrimaryBall X) ×ˢ gPrimaryBall y).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        have h2 : (((gUnits ×ˢ gPrimaryBall X) ×ˢ gPrimaryBall y).card : ℝ) ≤ 1600 * (X : ℝ) ^ 2 := by
          rw [Finset.card_product, Finset.card_product, card_gUnits, Nat.cast_mul, Nat.cast_mul]
          have ha := card_gPrimaryBall_le_twenty (by omega : 1 ≤ X)
          have hb : ((gPrimaryBall y).card : ℝ) ≤ 20 * (X : ℝ) :=
            (by exact_mod_cast Finset.card_le_card (fun k hk =>
              mem_gPrimaryBall.2 ⟨(mem_gPrimaryBall.1 hk).1, le_trans (mem_gPrimaryBall.1 hk).2 hy_leX⟩) :
              ((gPrimaryBall y).card : ℝ) ≤ ((gPrimaryBall X).card : ℝ)).trans ha
          have hmul := mul_le_mul ha hb (Nat.cast_nonneg _) (by positivity)
          push_cast; nlinarith only [hmul]
        exact (by exact_mod_cast h1 : (gChenBilinCount X z y d a : ℝ) ≤ _).trans h2
      have hmain_le : (gChenBilinTotal X z y : ℝ) / (gPhi d : ℝ) ≤ 1600 * (X : ℝ) ^ 2 := by
        have hdiv : (gChenBilinTotal X z y : ℝ) / (gPhi d : ℝ) ≤ (gChenBilinTotal X z y : ℝ) :=
          div_le_self (Nat.cast_nonneg _) hphi1
        linarith only [hdiv, htot_le]
      rw [abs_le]
      constructor <;> linarith only [hcnt_le, hmain_le,
        (Nat.cast_nonneg (gChenBilinCount X z y d a) : (0 : ℝ) ≤ (gChenBilinCount X z y d a : ℝ)),
        (by positivity : 0 ≤ (gChenBilinTotal X z y : ℝ) / (gPhi d : ℝ))]
    have hcardQ : (((gPrimaryBall Q).filter (fun d => IsCoprime a d)).card : ℝ) ≤ 20 * (N0 : ℝ) := by
      have h1 : (((gPrimaryBall Q).filter (fun d => IsCoprime a d)).card : ℝ) ≤ ((gPrimaryBall Q).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      have h2 := card_gPrimaryBall_le_twenty hQ
      have h3 : (Q : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast hQ_leN
      linarith only [h1, h2, h3]
    have hCs : Csmall ≤ max Csmall Cbig := le_max_left _ _
    have hX_leN : (X : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast hsmall
    have hN01 : (1 : ℝ) ≤ (N0 : ℝ) := by
      have : 1 ≤ N0 := le_trans (by norm_num : 1 ≤ 16) (le_max_left _ _)
      exact_mod_cast this
    calc ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
          |(gChenBilinCount X z y d a : ℝ) - (gChenBilinTotal X z y : ℝ) / (gPhi d : ℝ)|
        ≤ ∑ _d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d), 3200 * (X : ℝ) ^ 2 := Finset.sum_le_sum hper
      _ = (((gPrimaryBall Q).filter (fun d => IsCoprime a d)).card : ℝ) * (3200 * (X : ℝ) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (20 * (N0 : ℝ)) * (3200 * ((N0 : ℝ) * (X : ℝ))) := by
          have hxsq : (X : ℝ) ^ 2 ≤ (N0 : ℝ) * (X : ℝ) := by nlinarith only [hX_leN, hXpos]
          exact mul_le_mul hcardQ (by linarith only [hxsq]) (by positivity) (by positivity)
      _ ≤ Csmall * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
          rw [le_div_iff₀ (by positivity)]
          have hpow : (Real.log (X : ℝ)) ^ A ≤ (Real.log (N0 : ℝ)) ^ A :=
            Real.rpow_le_rpow hlogX_pos.le hlogX_leN hA.le
          have hN23 : (N0 : ℝ) ^ 2 ≤ (N0 : ℝ) ^ 3 := by nlinarith only [hN01]
          have hpow_nn : 0 ≤ (Real.log (N0 : ℝ)) ^ A := Real.rpow_nonneg (Real.log_nonneg hN01) A
          calc (20 * (N0 : ℝ)) * (3200 * ((N0 : ℝ) * (X : ℝ))) * (Real.log (X : ℝ)) ^ A
              ≤ 64000 * (N0 : ℝ) ^ 2 * (Real.log (N0 : ℝ)) ^ A * (X : ℝ) := by
                have := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 64000 * (N0 : ℝ) ^ 2 * (X : ℝ))
                linarith only [this]
            _ ≤ Csmall * (X : ℝ) := by
                refine mul_le_mul_of_nonneg_right ?_ hXpos.le
                dsimp only [Csmall]
                nlinarith only [hN23, hpow_nn]
      _ ≤ max Csmall Cbig * (X : ℝ) / (Real.log (X : ℝ)) ^ A :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCs hXpos.le) (by positivity)
  · -- Large X > N0 ≥ 16
    have hX_gt : N0 < X := Nat.lt_of_not_le hsmall
    have hX_ge : X0 ≤ (X : ℝ) :=
      (Nat.le_ceil X0).trans (by have : ⌈X0⌉₊ ≤ N0 := le_max_right _ _; exact_mod_cast (by omega : ⌈X0⌉₊ ≤ X))
    obtain ⟨hlog_X10, hX_exp2⟩ := hX0 (X : ℝ) hX_ge
    have hlogX_ge2 : (2 : ℝ) ≤ Real.log (X : ℝ) := by
      have := Real.log_le_log (Real.exp_pos 2) hX_exp2
      rwa [Real.log_exp] at this
    have hinv_phi : ∑ d ∈ gPrimaryBall Q, (1 : ℝ) / (gPhi d : ℝ) ≤ 1600 * (Real.log (X : ℝ)) ^ 2 := by
      have h1 := sum_inv_gPhi_le hQ
      have hlogQ : Real.log (Q : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < Q)) (by exact_mod_cast hQX)
      have h2 : (20 * (Real.log (Q : ℝ) + 1)) ^ 2 ≤ (40 * Real.log (X : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith only [hlogQ, hlogX_ge2]) 2
      linarith only [h1, h2]
    have hnc_sum : ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
        |(gBilinearMainSum X (X / z) y α β d).re - (gChenBilinTotal X z y : ℝ) / (gPhi d : ℝ)| ≤
        10 ^ 9 * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
      have hlogX1 : Real.log ((X : ℝ) + 1) ≤ 2 * Real.log (X : ℝ) := by
        have h1 : (X : ℝ) + 1 ≤ 2 * (X : ℝ) := by linarith only [hX1]
        have h2 := Real.log_le_log (by positivity) h1
        rw [Real.log_mul (by norm_num) hXpos.ne'] at h2
        have hlog2 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
          linarith only [this]
        linarith only [h2, hlog2, hlogX_ge2]
      have hlog_p1 : Real.log (X : ℝ) + 1 ≤ 2 * Real.log (X : ℝ) := by linarith only [hlogX_ge2]
      have hX_div_z : (X : ℝ) / (z : ℝ) ≤ (X : ℝ) ^ (9 / 10 : ℝ) := by
        calc (X : ℝ) / (z : ℝ) ≤ (X : ℝ) / (X : ℝ) ^ (1 / 10 : ℝ) :=
              div_le_div_of_nonneg_left hXpos.le (by positivity) hz_ge
          _ = (X : ℝ) ^ (9 / 10 : ℝ) := by
              rw [div_eq_iff (by positivity), ← Real.rpow_add hXpos]; norm_num
      have hlogX1_nn : 0 ≤ Real.log ((X : ℝ) + 1) := Real.log_nonneg (by linarith only [hX1])
      have hpow4 : (X : ℝ) ^ (9 / 10 : ℝ) * (Real.log (X : ℝ)) ^ 4 ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
        rw [le_div_iff₀ (by positivity)]
        have ha : (Real.log (X : ℝ)) ^ 4 * (Real.log (X : ℝ)) ^ A = (Real.log (X : ℝ)) ^ (A + 4) := by
          rw [← Real.rpow_natCast (Real.log (X : ℝ)) 4, ← Real.rpow_add hlogX_pos]; congr 1; push_cast; ring
        have hb : (Real.log (X : ℝ)) ^ (A + 4) ≤ (X : ℝ) ^ (1 / 10 : ℝ) :=
          (Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogX_ge2]) (by linarith)).trans hlog_X10
        have hc : (X : ℝ) ^ (9 / 10 : ℝ) * (X : ℝ) ^ (1 / 10 : ℝ) = (X : ℝ) := by
          rw [← Real.rpow_add hXpos]; norm_num
        calc (X : ℝ) ^ (9 / 10 : ℝ) * (Real.log (X : ℝ)) ^ 4 * (Real.log (X : ℝ)) ^ A
            = (X : ℝ) ^ (9 / 10 : ℝ) * ((Real.log (X : ℝ)) ^ 4 * (Real.log (X : ℝ)) ^ A) := by ring
          _ = (X : ℝ) ^ (9 / 10 : ℝ) * (Real.log (X : ℝ)) ^ (A + 4) := by rw [ha]
          _ ≤ (X : ℝ) ^ (9 / 10 : ℝ) * (X : ℝ) ^ (1 / 10 : ℝ) := mul_le_mul_of_nonneg_left hb (by positivity)
          _ = (X : ℝ) := hc
      calc ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
            |(gBilinearMainSum X (X / z) y α β d).re - (gChenBilinTotal X z y : ℝ) / (gPhi d : ℝ)|
          ≤ ∑ d ∈ gPrimaryBall Q,
              (4 / (gPhi d : ℝ)) * (2 * Real.log ((X : ℝ) + 1)) * (420 * ((X : ℝ) / (z : ℝ)) * (Real.log (X : ℝ) + 1)) :=
            (Finset.sum_le_sum fun d hd => hnc_per_d d (Finset.mem_filter.1 hd).1).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity)
        _ = 4 * (2 * Real.log ((X : ℝ) + 1)) * (420 * ((X : ℝ) / (z : ℝ)) * (Real.log (X : ℝ) + 1)) *
              ∑ d ∈ gPrimaryBall Q, (1 : ℝ) / (gPhi d : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
        _ ≤ 4 * (2 * (2 * Real.log (X : ℝ))) * (420 * (X : ℝ) ^ (9 / 10 : ℝ) * (2 * Real.log (X : ℝ))) *
              (1600 * (Real.log (X : ℝ)) ^ 2) := by
            have h1 : 2 * Real.log ((X : ℝ) + 1) ≤ 2 * (2 * Real.log (X : ℝ)) := by linarith only [hlogX1]
            have h2 : 420 * ((X : ℝ) / (z : ℝ)) * (Real.log (X : ℝ) + 1) ≤
                420 * (X : ℝ) ^ (9 / 10 : ℝ) * (2 * Real.log (X : ℝ)) :=
              mul_le_mul (by linarith only [hX_div_z]) hlog_p1 (by positivity) (by positivity)
            have h3 := mul_le_mul (by linarith only [h1] : 4 * (2 * Real.log ((X : ℝ) + 1)) ≤ 4 * (2 * (2 * Real.log (X : ℝ))))
              h2 (by positivity) (by positivity)
            exact mul_le_mul h3 hinv_phi (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        _ = 21504000 * ((X : ℝ) ^ (9 / 10 : ℝ) * (Real.log (X : ℝ)) ^ 4) := by ring
        _ ≤ 10 ^ 9 * ((X : ℝ) / (Real.log (X : ℝ)) ^ A) := by
            have hnn : 0 ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ A := by positivity
            have hmul := mul_le_mul_of_nonneg_left hpow4 (by norm_num : (0 : ℝ) ≤ 21504000)
            linarith only [hmul, hnn]
        _ = 10 ^ 9 * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by ring
    have htri : ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
        |(gChenBilinCount X z y d a : ℝ) - (gChenBilinTotal X z y : ℝ) / (gPhi d : ℝ)| ≤
        (∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
          ‖gBilinearCongSum X (X / z) y α β d a - gBilinearMainSum X (X / z) y α β d‖) +
        ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
          |(gBilinearMainSum X (X / z) y α β d).re - (gChenBilinTotal X z y : ℝ) / (gPhi d : ℝ)| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun d _ => ?_
      rw [hcong_eq d]
      have hre : |(gBilinearCongSum X (X / z) y α β d a).re - (gBilinearMainSum X (X / z) y α β d).re| ≤
          ‖gBilinearCongSum X (X / z) y α β d a - gBilinearMainSum X (X / z) y α β d‖ := by
        rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
      have h2 := abs_add_le
        ((gBilinearCongSum X (X / z) y α β d a).re - (gBilinearMainSum X (X / z) y α β d).re)
        ((gBilinearMainSum X (X / z) y α β d).re - (gChenBilinTotal X z y : ℝ) / (gPhi d : ℝ))
      have hrew : ((gBilinearCongSum X (X / z) y α β d a).re - (gBilinearMainSum X (X / z) y α β d).re) +
          ((gBilinearMainSum X (X / z) y α β d).re - (gChenBilinTotal X z y : ℝ) / (gPhi d : ℝ)) =
          (gBilinearCongSum X (X / z) y α β d a).re - (gChenBilinTotal X z y : ℝ) / (gPhi d : ℝ) := by ring
      rw [hrew] at h2
      linarith only [hre, h2]
    have hCb : Cbig ≤ max Csmall Cbig := le_max_right _ _
    have hcomb : Cbil * (X : ℝ) / (Real.log (X : ℝ)) ^ A + 10 ^ 9 * (X : ℝ) / (Real.log (X : ℝ)) ^ A =
        Cbig * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by dsimp only [Cbig]; ring
    calc ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
          |(gChenBilinCount X z y d a : ℝ) - (gChenBilinTotal X z y : ℝ) / (gPhi d : ℝ)|
        ≤ Cbig * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by linarith only [htri, hbil_main, hnc_sum, hcomb]
      _ ≤ max Csmall Cbig * (X : ℝ) / (Real.log (X : ℝ)) ^ A :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCb hXpos.le) (by positivity)

end
end GaussianChen


