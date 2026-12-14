import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DualPrimeRatioAlgebra (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DualFamily

open Finset

def primeUnits (N : ℕ) [NeZero N] : Finset (ZMod N)ˣ :=
  Finset.univ.filter (fun x => ((x : ZMod N).val).Prime)

def ratioSet (N : ℕ) [NeZero N] : Finset (ZMod N)ˣ :=
  (primeUnits N ×ˢ primeUnits N).image (fun pq => pq.1 * pq.2⁻¹)

theorem mem_primeUnits_iff (N : ℕ) [NeZero N] (x : (ZMod N)ˣ) :
    x ∈ primeUnits N ↔ ∃ p : ℕ, p.Prime ∧ p < N ∧ p.Coprime N ∧ (x : ZMod N) = p := by
  unfold primeUnits
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨_, hp⟩
    exact ⟨(x : ZMod N).val, hp, ZMod.val_lt _, ZMod.val_coe_unit_coprime x,
      (ZMod.natCast_zmod_val _).symm⟩
  · rintro ⟨p, hp, hpN, _, hx⟩
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hx, ZMod.val_natCast_of_lt hpN]
    exact hp

theorem mem_ratioSet_iff (N : ℕ) [NeZero N] (c : (ZMod N)ˣ) :
    c ∈ ratioSet N ↔ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < N ∧ q < N ∧ p.Coprime N ∧
      q.Coprime N ∧ (c : ZMod N) * q = p := by
  unfold ratioSet
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨u, v⟩, huv, hc⟩
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
    obtain ⟨p, hp, hpl, hpc, hup⟩ := (mem_primeUnits_iff N u).mp hu
    obtain ⟨q, hq, hql, hqc, hvq⟩ := (mem_primeUnits_iff N v).mp hv
    refine ⟨p, q, hp, hq, hpl, hql, hpc, hqc, ?_⟩
    have hc' : u * v⁻¹ = c := hc
    rw [← hc', ← hup, ← hvq, Units.val_mul, mul_assoc, Units.inv_mul, mul_one]
  · rintro ⟨p, q, hp, hq, hpl, hql, hpc, hqc, hmul⟩
    refine ⟨(ZMod.unitOfCoprime p hpc, ZMod.unitOfCoprime q hqc),
      Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact (mem_primeUnits_iff N _).mpr ⟨p, hp, hpl, hpc, ZMod.coe_unitOfCoprime p hpc⟩
    · exact (mem_primeUnits_iff N _).mpr ⟨q, hq, hql, hqc, ZMod.coe_unitOfCoprime q hqc⟩
    · show ZMod.unitOfCoprime p hpc * (ZMod.unitOfCoprime q hqc)⁻¹ = c
      rw [mul_inv_eq_iff_eq_mul]
      apply Units.ext
      rw [Units.val_mul, ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime]
      exact hmul.symm

theorem goldbach_iff_neg_one_mem_or_double (N : ℕ) [NeZero N] (_hN : 3 ≤ N) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N) ↔
      ((-1 : (ZMod N)ˣ) ∈ ratioSet N ∨ ∃ p : ℕ, p.Prime ∧ N = 2 * p) := by
  constructor
  · rintro ⟨p, q, hp, hq, hpq⟩
    by_cases hpN : p ∣ N
    · right
      have h1 : p ∣ p + q := by rw [hpq]; exact hpN
      have h2 : p ∣ q := (Nat.dvd_add_right (dvd_refl p)).mp h1
      have h3 : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp h2
      exact ⟨p, hp, by omega⟩
    by_cases hqN : q ∣ N
    · right
      have h1 : q ∣ p + q := by rw [hpq]; exact hqN
      have h2 : q ∣ p := (Nat.dvd_add_left (dvd_refl q)).mp h1
      have h3 : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp h2
      exact ⟨q, hq, by omega⟩
    left
    have hpc : p.Coprime N := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpN
    have hqc : q.Coprime N := (Nat.Prime.coprime_iff_not_dvd hq).mpr hqN
    have hp2 := hp.two_le
    have hq2 := hq.two_le
    have hpl : p < N := by omega
    have hql : q < N := by omega
    refine (mem_ratioSet_iff N (-1)).mpr ⟨p, q, hp, hq, hpl, hql, hpc, hqc, ?_⟩
    have hsum : (p : ZMod N) + (q : ZMod N) = 0 := by
      have h : ((p + q : ℕ) : ZMod N) = 0 := by rw [hpq]; exact ZMod.natCast_self N
      simpa using h
    rw [Units.val_neg, Units.val_one, neg_one_mul]
    exact (eq_neg_of_add_eq_zero_left hsum).symm
  · rintro (h | ⟨p, hp, hNp⟩)
    · obtain ⟨p, q, hp, hq, hpl, hql, -, -, hmul⟩ := (mem_ratioSet_iff N (-1)).mp h
      rw [Units.val_neg, Units.val_one, neg_one_mul] at hmul
      have hsum : ((p + q : ℕ) : ZMod N) = 0 := by
        push_cast
        rw [← hmul]
        ring
      have hdvd : N ∣ p + q := (ZMod.natCast_eq_zero_iff (p + q) N).mp hsum
      obtain ⟨k, hk⟩ := hdvd
      have hp2 := hp.two_le
      have hq2 := hq.two_le
      have hk1 : k = 1 := by
        rcases k with _ | _ | k
        · omega
        · rfl
        · nlinarith [Nat.zero_le (N * k)]
      subst hk1
      exact ⟨p, q, hp, hq, by omega⟩
    · exact ⟨p, p, hp, hp, by omega⟩

end Goldbach.DualFamily
