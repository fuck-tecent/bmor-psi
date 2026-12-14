import Conjectures.EmberEdisonNumberTheory.LixiangAdditiveNumberTheory.AnalyticNumberTheory.AdditiveNumberTheory.GoldbachDeweighting
import Conjectures.EmberEdisonNumberTheory.LixiangAdditiveNumberTheory.AnalyticNumberTheory.AdditiveNumberTheory.VinogradovThreePrimes

/-
SPDX-License-Identifier: Apache-2.0
Copyright lixiang90 and contributors.
Upstream project AnalyticNumberTheory by lixiang90 (GitHub).
Source AnalyticNumberTheory.AdditiveNumberTheory.GoldbachPrimeTripleAsymptotic (ee0c5f6412e1e6b564f60fda355415ff90173ee3).
Adapted for Goldbach Proofs.
-/

open Finset Real Filter Asymptotics
namespace LixiangAnalyticNumberTheory.AdditiveNumberTheory

private theorem primeTripleAsymptotic (T : ℕ→ℕ)
    (ho : ∀N,goldbachTernaryOddCount N≤T N) (ha : ∀N,T N≤goldbachTernaryCount N) :
    (fun N : ℕ => (T N:ℝ)-goldbachTernarySingularSeries N*(N:ℝ)^2/(2*(log N)^3)) =O[atTop]
      (fun N : ℕ => (N:ℝ)^2/(log N)^4) := by
  have H := goldbachTernary_deweight T ho ha (η:=1) le_rfl
    (by simpa using goldbachTernaryWeighted_asymptotic 1)
  norm_num at H
  exact H

theorem goldbachTernaryOddCount_asymptotic :
    (fun N : ℕ => (goldbachTernaryOddCount N:ℝ)-
      goldbachTernarySingularSeries N*(N:ℝ)^2/(2*(log N)^3)) =O[atTop]
      (fun N : ℕ => (N:ℝ)^2/(log N)^4) :=
  primeTripleAsymptotic _ (fun _ => le_rfl) goldbachTernaryOddCount_le_count

theorem goldbachTernaryCount_asymptotic :
    (fun N : ℕ => (goldbachTernaryCount N:ℝ)-
      goldbachTernarySingularSeries N*(N:ℝ)^2/(2*(log N)^3)) =O[atTop]
      (fun N : ℕ => (N:ℝ)^2/(log N)^4) :=
  primeTripleAsymptotic _ goldbachTernaryOddCount_le_count (fun _ => le_rfl)

end LixiangAnalyticNumberTheory.AdditiveNumberTheory
