import Conjectures.EmberEdisonNumberTheory.SuzukiSourceLargeLogBound.MathlibNt.SieveTheory.LinearSieve.Suzuki_SuzukiLemma143FullTail
import Conjectures.EmberEdisonNumberTheory.SuzukiSourceLargeLogBound.MathlibNt.SieveTheory.LinearSieve.Suzuki_SuzukiLemma143LogExponent
import Conjectures.EmberEdisonNumberTheory.SuzukiSourceLargeLogBound.MathlibNt.SieveTheory.LinearSieve.Suzuki_SuzukiProposition131iiLowerInternal

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.SieveTheory.LinearSieve.Suzuki.SuzukiClaim145ComparisonInternal (cached source closure from the current migration snapshot).
Adapted for Goldbach Proofs.
-/

open scoped Classical BigOperators
open Finset

namespace MathlibNt.SieveTheory

open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne

set_option maxHeartbeats 1200000 in
theorem claim145_natCeil_rpow_le
    {D : ℕ} {s : ℝ} (hD : 2 ≤ D) (hs : 2 ≤ s) :
    ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤ D := by
  have hDR : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
  have hs0 : 0 < s := by linarith
  have hexp : 1 / s ≤ (1 : ℝ) := by
    have : 1 ≤ s := by linarith
    simpa using (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) this)
  have hrpow : (D : ℝ) ^ (1 / s) ≤ (D : ℝ) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hDR hexp
  have hrpowD : (D : ℝ) ^ (1 / s) ≤ (D : ℝ) := by
    simpa using hrpow
  exact Nat.ceil_le.mpr hrpowD

set_option maxHeartbeats 1200000 in
theorem suzukiSourceL_mono
    {x y K : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    suzukiSourceL x K ≤ suzukiSourceL y K := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hy0 : 0 < y := hx0.trans_le hxy
  have hlogxy : Real.log x ≤ Real.log y :=
    Real.strictMonoOn_log.monotoneOn hx0 hy0 hxy
  have hquotxy : Real.log x / Real.log 2 ≤ Real.log y / Real.log 2 := by
    exact div_le_div_of_nonneg_right hlogxy hlog2.le
  have hquotx : 0 < Real.log x / Real.log 2 :=
    div_pos (Real.log_pos hx) hlog2
  have hquoty : 0 < Real.log y / Real.log 2 := hquotx.trans_le hquotxy
  unfold suzukiSourceL
  gcongr

set_option maxHeartbeats 1200000 in
theorem suzukiSourceL_natCeil_rpow_le
    {D : ℕ} {s K : ℝ} (hD : 2 ≤ D) (hs : 2 ≤ s) :
    suzukiSourceL (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) K ≤
      suzukiSourceL (D : ℝ) K := by
  have hpow : (1 : ℝ) < (D : ℝ) ^ (1 / s) := by
    have hD1 : (1 : ℝ) < (D : ℝ) := by exact_mod_cast (show 1 < D by omega)
    exact Real.one_lt_rpow hD1 (one_div_pos.mpr (by linarith))
  have hz1 : (1 : ℝ) < (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℕ) := by
    have hpow' : ((1 : ℕ) : ℝ) < (D : ℝ) ^ (1 / s) := by simpa using hpow
    exact_mod_cast ((Nat.lt_ceil).mpr hpow' : 1 < ⌈(D : ℝ) ^ (1 / s)⌉₊)
  apply suzukiSourceL_mono hz1
  exact_mod_cast claim145_natCeil_rpow_le hD hs

set_option maxHeartbeats 1200000 in
theorem claim14_5Scale_lower_of_proposition131ii
    (S : BoundingSieve) (H : Section13HatLayers)
    {N : ℕ} {D d Δ σ K C M s : ℝ}
    (hD : 1 < D) (hσ : 0 < σ) (hs : 0 < s)
    (hM : M ≤ s)
    (hprop : ∀ (sign : ErrorSign) (t : ℝ), M ≤ t →
      proposition131iiLowerProfile C t ≤ H.T sign t) :
    claim14_5VProduct S D * (Real.exp (Real.sqrt K) / (Real.log D * σ)) *
          ((1 + s ^ d / Real.log D) ^ s * s *
            proposition131iiLowerProfile C s) *
          (Real.log D) ^ (-Δ) ≤
      claim14_5Scale S H N D d Δ σ K s := by
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hbase : 0 < 1 + s ^ d / Real.log D := by
    have hpow : 0 ≤ s ^ d := Real.rpow_nonneg hs.le _
    have : 0 ≤ s ^ d / Real.log D := div_nonneg hpow hlogD.le
    linarith
  have hV : 0 ≤ claim14_5VProduct S D := by
    unfold claim14_5VProduct
    apply Finset.prod_nonneg
    intro p hp
    have hpS : p ∈ S.prodPrimes.primeFactors := (Finset.mem_filter.mp hp).1
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hpS
    have hpdiv : p ∣ S.prodPrimes := (Nat.mem_primeFactors.mp hpS).2.1
    exact sub_nonneg.mpr (S.nu_lt_one_of_prime p hpprime hpdiv).le
  have hfront : 0 ≤
      claim14_5VProduct S D *
        (Real.exp (Real.sqrt K) / (Real.log D * σ)) := by
    positivity
  have htail : 0 ≤ (Real.log D) ^ (-Δ) := Real.rpow_nonneg hlogD.le _
  have hpowbase : 0 ≤ (1 + s ^ d / Real.log D) ^ s :=
    Real.rpow_nonneg hbase.le _
  have hT := hprop (ErrorSign.ofDepth N) s hM
  unfold claim14_5Scale errorEnvelope
  norm_num [Section13HatLayers.kappaHat, Real.rpow_one]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hT (mul_nonneg hpowbase hs.le)) hfront)
    htail

set_option maxHeartbeats 1200000 in
theorem suzukiLemma14_3_le_claim145Scale_of_scalar_at
    (S : BoundingSieve) (H : Section13HatLayers)
    {N D : ℕ} {d Δ σ K C M C145 s : ℝ}
    (hlocal : HasDimensionOneLocalProductBound S K)
    (hD : 2 ≤ D) (hσ : 0 < σ) (hs : 2 ≤ s) (hM : M ≤ s)
    (hKpos : 0 < K) (hC145 : 0 ≤ C145)
    (hprop : ∀ (sign : ErrorSign) (t : ℝ), M ≤ t →
      proposition131iiLowerProfile C t ≤ H.T sign t)
    (hsourceLarge : Real.exp 1 * suzukiSourceL (D : ℝ) K ≤ s - 2)
    (hscalar :
      Real.exp
          (suzukiSourceL (D : ℝ) K +
            (s - 2) *
              (1 + Real.log (suzukiSourceL (D : ℝ) K) - Real.log (s - 2))) ≤
        C145 *
          (claim14_5VProduct S (D : ℝ) *
            (Real.exp (Real.sqrt K) / (Real.log (D : ℝ) * σ)) *
            ((1 + s ^ d / Real.log (D : ℝ)) ^ s * s *
              proposition131iiLowerProfile C s) *
            (Real.log (D : ℝ)) ^ (-Δ))) :
    suzukiActualT S N D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
      C145 * claim14_5Scale S H N (D : ℝ) d Δ σ K s := by
  let z : ℕ := ⌈(D : ℝ) ^ (1 / s)⌉₊
  let LD : ℝ := suzukiSourceL (D : ℝ) K
  let Lz : ℝ := suzukiSourceL (z : ℝ) K
  have hD1 : 1 < D := by omega
  have hLzle : Lz ≤ LD := by
    simpa [z, Lz, LD] using
      suzukiSourceL_natCeil_rpow_le (D := D) (s := s) (K := K) hD hs
  have hLz0 : 0 < Lz := by
    have hz2 : 2 ≤ z := by
      have hp : (1 : ℝ) < (D : ℝ) ^ (1 / s) :=
        Real.one_lt_rpow (by exact_mod_cast hD1)
          (one_div_pos.mpr (by linarith))
      have hz1nat : 1 < z := by
        dsimp [z]
        apply (Nat.lt_ceil).mpr
        simpa using hp
      omega
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogz : Real.log 2 ≤ Real.log (z : ℝ) := by
      exact Real.strictMonoOn_log.monotoneOn (by norm_num)
        (show (0 : ℝ) < (z : ℝ) by positivity) (by exact_mod_cast hz2)
    have hfirst : 0 ≤ Real.log (Real.log (z : ℝ) / Real.log 2) := by
      apply Real.log_nonneg
      exact (le_div_iff₀ hlog2).2 (by simpa using hlogz)
    have hsecond : 0 < Real.log (1 + K / Real.log 2) := by
      apply Real.log_pos
      have : 0 < K / Real.log 2 := div_pos hKpos hlog2
      linarith
    dsimp [Lz, suzukiSourceL]
    linarith
  have hlargeZ : Real.exp 1 * Lz ≤ s - 2 :=
    (mul_le_mul_of_nonneg_left hLzle (Real.exp_pos 1).le).trans hsourceLarge
  have htail := suzukiLemma14_3_natCeil_uniform_explicit
    (S := S) (N := N) (D := D) (z := z) (s := s) (K := K)
    hlocal hD1 hs rfl
  have hlog := floorTail_le_claim145_logExponent hLz0 hlargeZ htail
  have hlogmono :
      Real.exp
          (Lz + (s - 2) * (1 + Real.log Lz - Real.log (s - 2))) ≤
        Real.exp
          (LD + (s - 2) * (1 + Real.log LD - Real.log (s - 2))) := by
    apply Real.exp_le_exp.mpr
    have hLD0 : 0 < LD := hLz0.trans_le hLzle
    have hlogs : Real.log Lz ≤ Real.log LD :=
      Real.strictMonoOn_log.monotoneOn hLz0 hLD0 hLzle
    have hsnonneg : 0 ≤ s - 2 := sub_nonneg.mpr hs
    nlinarith [mul_le_mul_of_nonneg_left hlogs hsnonneg]
  have hlower := claim14_5Scale_lower_of_proposition131ii
    S H (N := N) (D := (D : ℝ)) (d := d) (Δ := Δ) (σ := σ)
      (K := K) (C := C) (M := M) (s := s)
      (by exact_mod_cast hD1) hσ (by linarith) hM hprop
  change suzukiActualT S N D z ≤ _
  exact hlog.trans (hlogmono.trans (hscalar.trans
    (mul_le_mul_of_nonneg_left hlower hC145)))

set_option maxHeartbeats 1200000 in
theorem claim14_5VProduct_lower_of_localProduct
    {S : BoundingSieve} {D K : ℝ} (hD : 2 ≤ D)
    (hlocal : HasDimensionOneLocalProductBound S K) :
    1 ≤ claim14_5VProduct S D *
      ((Real.log D / Real.log 2) * (1 + K / Real.log 2)) := by
  have hraw := hlocal 2 D (by norm_num) hD
  have hsets :
      S.prodPrimes.primeFactors.filter
          (fun p : ℕ => (2 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < D) =
        S.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < D) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hp, _hp2, hpD⟩
      exact ⟨hp, hpD⟩
    · rintro ⟨hp, hpD⟩
      have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
      exact ⟨hp, by exact_mod_cast hpprime.two_le, hpD⟩
  have hrewrite : suzukiLocalRatio S 2 D =
      (claim14_5VProduct S D)⁻¹ := by
    unfold suzukiLocalRatio claim14_5VProduct
    rw [hsets, Finset.prod_inv_distrib]
  have hraw' : (claim14_5VProduct S D)⁻¹ ≤
      (Real.log D / Real.log 2) * (1 + K / Real.log 2) := by
    rw [← hrewrite]
    exact hlocal 2 D (by norm_num) hD
  have hVpos : 0 < claim14_5VProduct S D := by
    unfold claim14_5VProduct
    apply Finset.prod_pos
    intro p hp
    have hpS : p ∈ S.prodPrimes.primeFactors := (Finset.mem_filter.mp hp).1
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hpS
    have hpdiv : p ∣ S.prodPrimes := (Nat.mem_primeFactors.mp hpS).2.1
    exact sub_pos.mpr (S.nu_lt_one_of_prime p hpprime hpdiv)
  have hmul := mul_le_mul_of_nonneg_left hraw' hVpos.le
  rw [mul_inv_cancel₀ (ne_of_gt hVpos)] at hmul
  simpa [mul_assoc] using hmul

set_option maxHeartbeats 1200000 in
theorem claim145_caseB_scalar_exponent_comparison
    {x q L s b C Q : ℝ}
    (hx : 0 < x) (_hq : 0 < q) (hL : 1 ≤ L) (hs : 4 ≤ s)
    (hQ : 0 < Q) (hqlog : q = Real.log x)
    (habsorb : L + 2 * Real.log s + 3 * q + |Real.log Q| ≤ s)
    (hgap : Real.log L + Real.log (Real.log (3 * s)) + C + 2 + Real.log 2 ≤
      Real.log b) :
    Real.exp
        (L + (s - 2) * (1 + Real.log L - Real.log (s - 2))) ≤
      Q / x ^ 3 *
        Real.exp (s * Real.log b - s * Real.log s -
          s * Real.log (Real.log (3 * s)) - C * s) := by
  have hs0 : 0 < s := by linarith
  have hsHalf : s / 2 ≤ s - 2 := by linarith
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg hL
  have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have hlogHalf : Real.log s - Real.log 2 ≤ Real.log (s - 2) := by
    rw [← Real.log_div (ne_of_gt hs0) (by norm_num : (2 : ℝ) ≠ 0)]
    exact Real.log_le_log (by positivity) hsHalf
  have hleft :
      L + (s - 2) * (1 + Real.log L - Real.log (s - 2)) ≤
        L + s * (1 + Real.log L - Real.log s + Real.log 2) +
          2 * Real.log s := by
    have hmul := mul_le_mul_of_nonneg_left
      (sub_le_sub_left hlogHalf (1 + Real.log L))
      (sub_nonneg.mpr (by linarith : 2 ≤ s))
    nlinarith
  have hmain :
      L + s * (1 + Real.log L - Real.log s + Real.log 2) +
          2 * Real.log s + 3 * q - Real.log Q ≤
        s * Real.log b - s * Real.log s -
          s * Real.log (Real.log (3 * s)) - C * s := by
    have hgap' := mul_le_mul_of_nonneg_left hgap (show 0 ≤ s by linarith)
    have hlogQ : -Real.log Q ≤ |Real.log Q| := neg_le_abs _
    nlinarith
  have hexp :
      Real.exp
          (L + (s - 2) * (1 + Real.log L - Real.log (s - 2))) ≤
        Real.exp
          (s * Real.log b - s * Real.log s -
            s * Real.log (Real.log (3 * s)) - C * s - 3 * q + Real.log Q) := by
    apply Real.exp_le_exp.mpr
    linarith
  calc
    _ ≤ Real.exp (s * Real.log b - s * Real.log s -
          s * Real.log (Real.log (3 * s)) - C * s - 3 * q + Real.log Q) := hexp
    _ = Q / x ^ 3 *
        Real.exp (s * Real.log b - s * Real.log s -
          s * Real.log (Real.log (3 * s)) - C * s) := by
      rw [Real.exp_add, Real.exp_log hQ]
      rw [show s * Real.log b - s * Real.log s -
          s * Real.log (Real.log (3 * s)) - C * s - 3 * q =
          -3 * q + (s * Real.log b - s * Real.log s -
            s * Real.log (Real.log (3 * s)) - C * s) by ring]
      rw [Real.exp_add, hqlog]
      rw [show -3 * Real.log x = -Real.log x + (-Real.log x + -Real.log x) by ring,
        Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log hx]
      field_simp

end MathlibNt.SieveTheory
