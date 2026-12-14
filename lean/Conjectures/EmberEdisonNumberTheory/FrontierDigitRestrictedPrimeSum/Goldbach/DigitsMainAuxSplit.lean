import Conjectures.EmberEdisonNumberTheory.FrontierDigitRestrictedPrimeSum.Goldbach.DigitsDefs
import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow.Goldbach.ModelMajor

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DigitsMainAuxSplit (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach

open Finset Filter
open scoped Classical
open Goldbach.Digits

namespace DigitsMain

noncomputable section

def Tq (g b k q : ℕ) : ℝ :=
  ∑ h ∈ (range q).filter (fun h => Nat.Coprime h q), ‖digitSum g b k ((h : ℝ) / q)‖

theorem fracMass_eq (g b k : ℕ) (Q : Finset ℕ) :
    fracMass g b k Q = ∑ q ∈ Q, Tq g b k q / (Nat.totient q : ℝ) := rfl

theorem Tq_nonneg (g b k q : ℕ) : 0 ≤ Tq g b k q :=
  Finset.sum_nonneg (fun _ _ => norm_nonneg _)

theorem sum_Icc_split {g Q0 : ℕ} (hg : 0 < g) (hgQ : g ≤ Q0) (F : ℕ → ℝ)
    (hF : ∀ q, ¬ Squarefree q → F q = 0) :
    ∑ q ∈ Icc 1 Q0, F q = ∑ q ∈ g.divisors, F q + ∑ q ∈ badModuli g Q0, F q := by
  have hdisj : Disjoint g.divisors (badModuli g Q0) := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    have h1 : q ∣ g := (Nat.mem_divisors.1 hq1).1
    have h2 : ¬ q ∣ g := (Finset.mem_filter.1 hq2).2.2
    exact h2 h1
  rw [← Finset.sum_union hdisj]
  symm
  apply Finset.sum_subset
  · intro q hq
    rcases Finset.mem_union.1 hq with h | h
    · have h1 := Nat.mem_divisors.1 h
      exact Finset.mem_Icc.2 ⟨Nat.pos_of_dvd_of_pos h1.1 hg, (Nat.le_of_dvd hg h1.1).trans hgQ⟩
    · exact (Finset.mem_filter.1 h).1
  · intro q hq hq'
    apply hF
    intro hsq
    apply hq'
    by_cases hdvd : q ∣ g
    · exact Finset.mem_union_left _ (Nat.mem_divisors.2 ⟨hdvd, hg.ne'⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hq, hsq, hdvd⟩)

theorem kluyver_sum (hk : dg_kluyver) (g b k N q : ℕ) (hq : 0 < q)
    (hA : ∀ a ∈ digitSet g b k, a ≤ N) :
    (((∑ a ∈ digitSet g b k, ModelCount.ram q (N - a) : ℝ)) : ℂ) =
      ∑ h ∈ (range q).filter (fun h => Nat.Coprime h q),
        e ((h : ℝ) * N / q) * (starRingEnd ℂ) (digitSum g b k ((h : ℝ) / q)) := by
  rw [Complex.ofReal_sum]
  rw [Finset.sum_congr rfl (fun a _ => hk q (N - a) hq)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  unfold digitSum
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  rw [Fourier.conj_e, ← Fourier.e_add]
  congr 1
  have h1 := hA a ha
  rw [Nat.cast_sub h1]
  ring

theorem kluyver_bound (hk : dg_kluyver) (g b k N q : ℕ) (hq : 0 < q)
    (hA : ∀ a ∈ digitSet g b k, a ≤ N) :
    |∑ a ∈ digitSet g b k, ModelCount.ram q (N - a)| ≤ Tq g b k q := by
  have h := kluyver_sum hk g b k N q hq hA
  have h1 : |∑ a ∈ digitSet g b k, ModelCount.ram q (N - a)| =
      ‖(((∑ a ∈ digitSet g b k, ModelCount.ram q (N - a) : ℝ)) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [h1, h]
  refine (norm_sum_le _ _).trans ?_
  unfold Tq
  refine Finset.sum_le_sum (fun h _ => ?_)
  rw [norm_mul, ModelMajor.norm_e, one_mul, Complex.norm_conj]

end

end DigitsMain

end Goldbach
