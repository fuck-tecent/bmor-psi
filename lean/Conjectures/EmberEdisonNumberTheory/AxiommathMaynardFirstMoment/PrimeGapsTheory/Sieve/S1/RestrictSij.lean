import Conjectures.EmberEdisonNumberTheory.AxiommathMaynardFirstMoment.PrimeGapsTheory.Sieve.S1.Decoupling

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Axiom Math.
https://github.com/AxiomMath/PrimeGapsLib
Source PrimeGapsTheory.Sieve.S1.RestrictSij (cached source snapshot).
Adapted for Goldbach Proofs.
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/

namespace PrimeGaps
namespace LemS1RestrictSij

open scoped BigOperators
open ArithmeticFunction

noncomputable def SigmaRestr {k : ℕ} (D : Finset (Fin k → ℕ)) (lam : (Fin k → ℕ) → ℝ) : ℝ :=
  ∑ d ∈ D, ∑ e ∈ D, ∑ u ∈ uDomain d e,
    ∑ s ∈ {s ∈ (sDomain d e) | RestrictedCoprime u s}, T lam u s d e

theorem restrictedCoprime_of_dvd {k : ℕ} {d e u : Fin k → ℕ} {s : Fin k → Fin k → ℕ}
    (hudvd : ∀ i, u i ∣ d i ∧ u i ∣ e i)
    (hsdvd : ∀ i j, i ≠ j → s i j ∣ d i ∧ s i j ∣ e j)
    (hdcop : ∀ i j, i ≠ j → (d i).Coprime (d j))
    (hecop : ∀ i j, i ≠ j → (e i).Coprime (e j)) :
    RestrictedCoprime u s := by
  intro i j hij
  exact ⟨((hecop j i hij.symm).coprime_dvd_right (hudvd i).2).coprime_dvd_left (hsdvd i j hij).2,
    ((hdcop i j hij).coprime_dvd_right (hudvd j).1).coprime_dvd_left (hsdvd i j hij).1,
    fun a haj hai ↦ ((hecop j a haj.symm).coprime_dvd_right
      (hsdvd i a hai.symm).2).coprime_dvd_left (hsdvd i j hij).2,
    fun b hbi hbj ↦ ((hdcop i b hbi.symm).coprime_dvd_right
      (hsdvd b j hbj).1).coprime_dvd_left (hsdvd i j hij).1⟩

theorem lem_S1_sij_coprimality {k : ℕ} (lam : (Fin k → ℕ) → ℝ)
    (hlam : HasPositivePairwiseCoprimeSupport lam)
    (u : Fin k → ℕ) (s : Fin k → Fin k → ℕ) (d e : Fin k → ℕ)
    (hu : u ∈ uDomain d e) (hs : s ∈ sDomain d e)
    (hTne : T lam u s d e ≠ 0) :
    RestrictedCoprime u s := by
  have hlamprod : lam d * lam e ≠ 0 := fun h0 ↦ hTne (by unfold T; rw [h0]; ring)
  obtain ⟨-, hdcop⟩ := hlam d (left_ne_zero_of_mul hlamprod)
  obtain ⟨-, hecop⟩ := hlam e (right_ne_zero_of_mul hlamprod)
  have hu_mem : ∀ i, u i ∈ (Nat.gcd (d i) (e i)).divisors := fun i ↦ by
    simpa [uDomain] using (Fintype.mem_piFinset).mp hu i
  have hs_mem : ∀ i j, s i j ∈ sEntryDomain d e i j :=
    fun i j ↦ (Fintype.mem_piFinset).mp ((Fintype.mem_piFinset).mp hs i) j
  have hudvd : ∀ i, u i ∣ d i ∧ u i ∣ e i :=
    fun i ↦ Nat.dvd_gcd_iff.mp ((Nat.mem_divisors).mp (hu_mem i)).1
  have hsdvd : ∀ i j, i ≠ j → s i j ∣ d i ∧ s i j ∣ e j := by
    intro i j hij
    have hmem := hs_mem i j
    rw [sEntryDomain, if_neg hij] at hmem
    exact Nat.dvd_gcd_iff.mp ((Nat.mem_divisors).mp hmem).1
  exact restrictedCoprime_of_dvd hudvd hsdvd hdcop hecop

theorem lem_S1_restrict_sij {k : ℕ} (D : Finset (Fin k → ℕ)) (lam : (Fin k → ℕ) → ℝ)
    (hlam : HasPositivePairwiseCoprimeSupport lam) :
    SigmaRestr D lam = SigmaFull D lam := by
  unfold SigmaRestr SigmaFull
  refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun e _ ↦
    Finset.sum_congr rfl fun u hu ↦ Finset.sum_filter_of_ne fun s hs hTne ↦
      lem_S1_sij_coprimality lam hlam u s d e hu hs hTne

end LemS1RestrictSij

end PrimeGaps
