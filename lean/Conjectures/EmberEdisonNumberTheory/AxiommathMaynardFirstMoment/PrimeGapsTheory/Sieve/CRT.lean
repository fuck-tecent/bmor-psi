import Mathlib.Data.Nat.Dist
import Conjectures.EmberEdisonNumberTheory.AxiommathMaynardSecondMoment.PrimeGapsTheory.Foundations.SieveDatum

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Axiom Math.
https://github.com/AxiomMath/PrimeGapsLib
Source PrimeGapsTheory.Sieve.CRT (cached source snapshot).
Adapted for Goldbach Proofs.
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/

section

open Finset

namespace Int

theorem coprime_of_modEq {a r M : ℤ} (hmod : a ≡ r [ZMOD M]) (hcop : IsCoprime r M) :
    IsCoprime a M := by
  obtain ⟨s, hs⟩ := Int.modEq_iff_dvd.1 hmod
  rw [show a = r + M * (-s) by linarith]
  exact hcop.add_mul_left_left (-s)

theorem crt2 (a b : ℤ) (hab : IsCoprime a b) (r1 r2 : ℤ) :
    ∃ x : ℤ, x ≡ r1 [ZMOD a] ∧ x ≡ r2 [ZMOD b] := by
  obtain ⟨u, v, huv⟩ := hab
  refine ⟨r1 * (v * b) + r2 * (u * a), Int.modEq_iff_dvd.2 ⟨r1 * u - r2 * u, ?_⟩,
    Int.modEq_iff_dvd.2 ⟨r2 * v - r1 * v, ?_⟩⟩
  · linear_combination (-r1) * huv
  · linear_combination (-r2) * huv

theorem crt2_equiv (a b : ℤ) (hab : IsCoprime a b) (x : ℤ) (p : ℤ) :
    (p ≡ x [ZMOD a] ∧ p ≡ x [ZMOD b]) ↔ p ≡ x [ZMOD a * b] := by
  rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd, Int.modEq_iff_dvd]
  exact ⟨fun h ↦ hab.mul_dvd h.1 h.2,
    fun h ↦ ⟨(dvd_mul_right a b).trans h, (dvd_mul_left b a).trans h⟩⟩

theorem crt_equiv {ι : Type*} (s : Finset ι) (M R : ι → ℤ)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (M i) (M j)) :
    ∃ x : ℤ, ∀ p, (∀ i ∈ s, p ≡ R i [ZMOD M i]) ↔ p ≡ x [ZMOD ∏ i ∈ s, M i] := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, fun p ↦ by simp [Int.ModEq]⟩
  | @insert a s ha ih =>
    obtain ⟨x, hx⟩ := ih fun i hi j hj hij ↦
      hcop i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij
    have hcopP : IsCoprime (M a) (∏ i ∈ s, M i) := IsCoprime.prod_right fun i hi ↦
      hcop a (mem_insert_self a s) i (mem_insert_of_mem hi) (by rintro rfl; exact ha hi)
    obtain ⟨y, hy1, hy2⟩ := crt2 (M a) (∏ i ∈ s, M i) hcopP (R a) x
    refine ⟨y, fun p ↦ ?_⟩
    rw [Finset.prod_insert ha, ← crt2_equiv (M a) (∏ i ∈ s, M i) hcopP y p]
    refine ⟨fun hp ↦ ⟨(hp a (mem_insert_self a s)).trans hy1.symm,
      ((hx p).mp fun i hi ↦ hp i (mem_insert_of_mem hi)).trans hy2.symm⟩, ?_⟩
    rintro ⟨hpa, hps⟩ i hi
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact hpa.trans hy1
    · exact (hx p).mpr (hps.trans hy2) i hi'

end Int

namespace Nat

theorem abs_sub_cast_eq_dist (a b : ℕ) : |(a : ℝ) - (b : ℝ)| = ((a.dist b : ℕ) : ℝ) := by
  rcases le_total a b with hle | hle
  · rw [Nat.dist_eq_sub_of_le hle, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hle))]
    push_cast [Nat.cast_sub hle]
    ring
  · rw [Nat.dist_eq_sub_of_le_right hle, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hle))]
    push_cast [Nat.cast_sub hle]
    ring

end Nat

namespace PrimeGaps

theorem primeFactor_large (N : ℝ) (m p : ℕ) (hcop : Nat.Coprime m (primorial ⌊D₀ N⌋₊))
    (hp : p.Prime) (hpm : p ∣ m) : D₀ N < (p : ℝ) := by
  have hpW : ¬ p ∣ primorial ⌊D₀ N⌋₊ := fun hpW ↦
    hp.one_lt.ne' ((Nat.Coprime.coprime_dvd_left hpm hcop).eq_one_of_dvd hpW)
  by_contra! hle
  refine hpW ?_
  unfold primorial
  refine Finset.dvd_prod_of_mem _ ?_
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨Nat.lt_succ_of_le (Nat.le_floor hle), hp⟩

theorem lcm_prime_factor_large {k : ℕ} (N : ℝ) (d e : Fin k → ℕ)
    (hcd : (∏ i, d i).Coprime (primorial ⌊D₀ N⌋₊))
    (hce : (∏ i, e i).Coprime (primorial ⌊D₀ N⌋₊))
    (i : Fin k) (p : ℕ) (hp : p.Prime) (hpi : p ∣ Nat.lcm (d i) (e i)) :
    D₀ N < (p : ℝ) := by
  rcases hp.dvd_mul.mp (hpi.trans (Nat.lcm_dvd_mul (d i) (e i))) with hpd | hpe
  · exact primeFactor_large N (∏ i, d i) p hcd hp
      (hpd.trans (Finset.dvd_prod_of_mem d (Finset.mem_univ i)))
  · exact primeFactor_large N (∏ i, e i) p hce hp
      (hpe.trans (Finset.dvd_prod_of_mem e (Finset.mem_univ i)))

theorem D0_tendsto_atTop : Filter.Tendsto D₀ Filter.atTop Filter.atTop := by
  unfold D₀
  exact Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)

theorem exists_shift_gap_threshold {k : ℕ} (h : Fin k → ℕ) :
    ∃ N₀ : ℝ, 3 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N →
      ∀ i j : Fin k, i ≠ j → ((h i).dist (h j) : ℝ) + 1 ≤ D₀ N := by
  let f : Fin k × Fin k → ℝ := fun p => ((h p.1).dist (h p.2) : ℝ)
  let S : ℝ := ∑ p, f p
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (D0_tendsto_atTop.eventually_ge_atTop (S + 1))
  refine ⟨max M 3, le_max_right _ _, fun N hN i j _ ↦ ?_⟩
  have hbig : S + 1 ≤ D₀ N := hM N ((le_max_left M 3).trans hN)
  have hnonneg (p : Fin k × Fin k) : 0 ≤ f p := Nat.cast_nonneg _
  have hle : f (i, j) ≤ S :=
    Finset.single_le_sum (f := f) (fun p _ => hnonneg p) (Finset.mem_univ (i, j))
  exact (add_le_add_left hle 1).trans hbig

end PrimeGaps

end
