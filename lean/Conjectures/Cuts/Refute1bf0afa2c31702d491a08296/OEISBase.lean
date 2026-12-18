import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Primorial
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

/-
Attribution and license notices.

The A034693 sequence definition, least-prime lemmas, asymptotic targets and refutation
are adapted from public research repositories under the Apache License, Version 2.0:

- The Formal Conjectures Authors, google-deepmind/formal-conjectures,
  FormalConjectures/OEIS/34693.lean, commit 3bc39c3ca064f803f3c959ece04039846e6b3b33.
  Copyright 2025, 2026 The Formal Conjectures Authors.
- AItoBit/formal-conjectures, OEISCompanion/Batch04/{OEIS,Greathouse}.lean and NOTICE,
  commit 8fdab98dc4d029b5aff9037d9cd1978e91b245f5. OEIS batch 04, 12 December 2026.
  The sequence and target definitions are adapted from The Formal Conjectures Authors.
  Greathouse.lean adapts the construction to a new family of linear forms.
- OpenAI, LongGapsBetweenPrimes.lean, commit 03a1190d0bc5502d9f54eeb60ad3e45e22b0df0b,
  Apache-2.0. Original notice: Formalization of the paper Improved Long Gaps Between
  Primes by OpenAI. Released under Apache 2.0 license as described in the file LICENSE.
  SPDX-License-Identifier: Apache-2.0

The mathematical declarations are preserved. Changes are limited to packaging into
helper modules, attribution comments, and small line-layout and toolchain compatibility
updates required by the current toolchain and static proof-file guard.
-/

namespace Real

noncomputable def nthRoot (n : ℕ) (r : ℝ) : ℝ :=
  if Even n then r ^ (n⁻¹ : ℝ) else SignType.sign r ^ n * abs r ^ (n⁻¹ : ℝ)

end Real

namespace OeisA34693

noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun k ↦ (k * n + 1).Prime) 0

def target1 : Prop := ∀ {n : ℕ}, 1 < n → ∃ k < n, (n * k + 1).Prime

def target2 : Prop := ∀ {n : ℕ}, 0 < n → ∃ k : ℕ,
    k < 1 + (Real.nthRoot 4 n) ^ 3 ∧ (n * k + 1).Prime

theorem candidate {n : ℕ} (hn : 0 < n) : ∃ k, (k * n + 1).Prime := by
  obtain ⟨p,hp,_,he⟩ := Nat.exists_prime_gt_modEq_one 1 hn.ne'
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' hp.pos).mp he.symm
  refine ⟨k, ?_⟩
  rwa [Nat.mul_comm k n, ← hk, Nat.sub_add_cancel hp.pos]

theorem least_spec {n : ℕ} (hn : 0 < n) : (n * a n + 1).Prime := by
  rw [Nat.mul_comm, a, Nat.nth_zero]
  exact Nat.sInf_mem (s := Set.ofPred (fun k : ℕ => (k * n + 1).Prime)) (candidate hn)

theorem least_le {n k : ℕ} (h : (n * k + 1).Prime) : a n ≤ k := by
  rw [a, Nat.nth_zero]
  exact Nat.sInf_le (s := Set.ofPred (fun j : ℕ => (j * n + 1).Prime))
    (show (k * n + 1).Prime by rwa [Nat.mul_comm])

theorem least_pos {n : ℕ} (hn : 0 < n) : 0 < a n := by
  have h := (least_spec hn).two_le
  by_contra! he
  rw [Nat.eq_zero_of_le_zero he, Nat.mul_zero] at h
  omega

theorem bound_iff {n : ℕ} (hn : 0 < n) :
    a n < n ↔ ∃ k < n, (n * k + 1).Prime := by
  refine ⟨fun h => ⟨a n,h,least_spec hn⟩, ?_⟩
  rintro ⟨k,hk,hp⟩
  exact (least_le hp).trans_lt hk

/-- Eliminate the real root and keep the strict bound, including n=1. -/
theorem root_bound_iff {n k : ℕ} (hk : 0 < k) :
    (k : ℝ) < 1 + (Real.nthRoot 4 n) ^ 3 ↔ (k-1)^4 < n^3 := by
  let x := Real.nthRoot 4 n
  have hx : x = (n : ℝ) ^ (((4 : ℕ) : ℝ)⁻¹) := by
    unfold x Real.nthRoot
    exact if_pos (by decide : Even 4)
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hx4 : x^4 = (n : ℝ) := by
    rw [hx]
    exact Real.rpow_inv_natCast_pow (by positivity) (by norm_num)
  have h1 : (k : ℝ) < 1 + x ^ 3 ↔ ((k-1 : ℕ) : ℝ) < x^3 := by
    rw [Nat.cast_sub hk, Nat.cast_one]
    constructor <;> intro h <;> linarith
  rw [h1, ← pow_lt_pow_iff_left₀ (by positivity : (0 : ℝ) ≤ ((k-1 : ℕ) : ℝ))
    (by positivity : 0 ≤ x^3) (by decide : (4 : ℕ) ≠ 0)]
  rw [← pow_mul, Nat.mul_comm 3 4, pow_mul, hx4]
  exact_mod_cast Iff.rfl

theorem stronger_iff {n : ℕ} (hn : 0 < n) :
    (∃ k : ℕ, k < 1 + (Real.nthRoot 4 n) ^ 3 ∧ (n*k+1).Prime) ↔
      (a n-1)^4 < n^3 := by
  rw [← root_bound_iff (least_pos hn)]
  refine ⟨?_,fun h => ⟨a n,h,least_spec hn⟩⟩
  rintro ⟨k,hk,hp⟩
  exact lt_of_le_of_lt (Nat.cast_le.mpr (least_le hp)) hk

theorem stronger_implies : target2 → target1 := by
  intro h n hn
  by_cases h4 : n < 4
  · have hh : n = 2 ∨ n = 3 := by omega
    rcases hh with rfl | rfl
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
  rw [← bound_iff (show 0 < n by omega)]
  have hb := (stronger_iff (show 0 < n by omega)).mp (h (by omega))
  by_contra! hle
  have hc := Nat.pow_le_pow_left (Nat.sub_le_sub_right hle 1) 4
  have hge : n^3 ≤ (n-1)^4 := by
    obtain ⟨r,rfl⟩ : ∃ r, n = r+4 := ⟨n-4,by omega⟩
    rw [show r+4-1 = r+3 by omega]
    nlinarith only [Nat.zero_le r, Nat.zero_le (r^2), Nat.zero_le (r^3), Nat.zero_le (r^4)]
  exact hb.not_ge (hge.trans hc)

end OeisA34693

/-
Copyright 2025, 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
The targets are adapted from FormalConjectures/OEIS/34693.lean.
-/

namespace OeisA34693

open Filter Asymptotics

def target3 : Prop :=
  (fun n ↦ (a n : ℝ)) =O[atTop] (fun n ↦ Real.log n * Real.log (Real.log n))

def target4 : Prop :=
  ¬BddAbove (Set.range fun n ↦ a n / (Real.log n * Real.log (Real.log n)))

noncomputable def scale (x : ℝ) : ℝ := Real.log x * Real.log (Real.log x)

private theorem log_large : ∀ᶠ n : ℕ in atTop, 1 < Real.log (n : ℝ) :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) (eventually_gt_atTop (1 : ℝ))

private theorem scale_pos {x : ℝ} (h : 1 < Real.log x) : 0 < scale x :=
  mul_pos (lt_trans zero_lt_one h) (Real.log_pos h)

theorem target3_iff_eventually : target3 ↔
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, (a n : ℝ) ≤ C * scale n := by
  unfold target3
  rw [Asymptotics.isBigO_iff]
  apply exists_congr
  intro C
  apply Filter.eventually_congr
  filter_upwards [log_large] with n hn
  change ‖(a n : ℝ)‖ ≤ C * ‖scale n‖ ↔ _
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (scale_pos hn).le]

/-- Totalized real division at the finitely many exceptional inputs has no effect. -/
theorem target3_iff_bounded : target3 ↔
    BddAbove (Set.range fun n : ℕ ↦ (a n : ℝ) / scale n) := by
  rw [target3_iff_eventually]
  constructor
  · rintro ⟨C, hC⟩
    apply Filter.IsBoundedUnder.bddAbove_range
    apply Filter.isBoundedUnder_of_eventually_le (a := C)
    filter_upwards [hC, log_large] with n hc hn
    exact (div_le_iff₀ (scale_pos hn)).mpr hc
  · rintro ⟨C, hC⟩
    refine ⟨C, ?_⟩
    filter_upwards [log_large] with n hn
    exact (div_le_iff₀ (scale_pos hn)).mp (hC (Set.mem_range_self n))

theorem target4_iff_not_target3 : target4 ↔ ¬target3 :=
  not_congr target3_iff_bounded.symm

theorem target4_iff_arbitrarily_large : target4 ↔
    ∀ (C : ℝ) (N : ℕ), ∃ n ≥ N, C * scale n < (a n : ℝ) := by
  rw [target4_iff_not_target3, target3_iff_eventually]
  simp only [eventually_atTop]
  push Not
  rfl

end OeisA34693

namespace OeisA34693

open Filter

/-- At an inverse of r modulo m, the first successful index lands on a unit shifted by r. -/
theorem shifted_coprime {m r n : ℕ} (hm : 0 < m) (hn : m ≤ n)
    (hi : n * r ≡ 1 [MOD m]) : (r + a n).Coprime m := by
  have hpr := least_spec (hm.trans_le hn)
  have hpos := least_pos (hm.trans_le hn)
  have hlt : m < n * a n + 1 := Nat.lt_succ_of_le (hn.trans (Nat.le_mul_of_pos_right _ hpos))
  have hc : (n * a n + 1).Coprime m :=
    hpr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hm hlt)
  have he : n * (r + a n) ≡ n * a n + 1 [MOD m] := by
    rw [mul_add, add_comm (n * r)]
    exact hi.add_left _
  have hcm : (n * (r + a n)).Coprime m := by
    rw [Nat.coprime_iff_gcd_eq_one, he.gcd_eq]
    exact hc.gcd_eq_one
  exact hcm.of_dvd_left (dvd_mul_left _ _)

end OeisA34693
