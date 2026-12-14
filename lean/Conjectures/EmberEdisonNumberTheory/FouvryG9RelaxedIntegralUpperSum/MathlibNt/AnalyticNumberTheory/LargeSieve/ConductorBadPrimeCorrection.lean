import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.AnalyticNumberTheory.LargeSieve.ConductorChangeLevelLedger

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.AnalyticNumberTheory.LargeSieve.ConductorBadPrimeCorrection (cached migration snapshot).
Adapted for Goldbach Proofs.
-/

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset
open scoped BigOperators

noncomputable section

theorem not_isCoprime_iff_exists_primeFactor_dvd
    {q : ℕ} (hq : 0 < q) (n : ℤ) :
    ¬ IsCoprime n q ↔ ∃ p ∈ q.primeFactors, (p : ℤ) ∣ n := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  constructor
  · intro hg
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg
    refine ⟨p, Nat.mem_primeFactors.mpr ⟨hp, ?_, hq.ne'⟩, ?_⟩
    · have hpqz : (p : ℤ) ∣ (q : ℤ) := (Int.dvd_gcd_iff.mp hpg).2
      simpa using (Int.natCast_dvd.mp hpqz)
    · exact (Int.dvd_gcd_iff.mp hpg).1
  · rintro ⟨p, hpq, hpn⟩ hg
    have hp := (Nat.mem_primeFactors.mp hpq).1
    have hpq' : (p : ℤ) ∣ (q : ℤ) := by
      exact_mod_cast (Nat.mem_primeFactors.mp hpq).2.1
    have hpg : p ∣ n.gcd q := Int.dvd_gcd hpn hpq'
    rw [hg] at hpg
    exact hp.not_dvd_one hpg

theorem sum_biUnion_le_sum_sum_nonneg
    {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    (w : β → ℝ) (hw : ∀ x, 0 ≤ w x) :
    (∑ x ∈ s.biUnion t, w x) ≤ ∑ a ∈ s, ∑ x ∈ t a, w x := by
  classical

  have hcover : (s.sigma t).image (fun p => p.2) = s.biUnion t := by
    ext x
    simp
  rw [← hcover, Finset.sum_sigma']
  exact Finset.sum_image_le_of_nonneg (fun x _ => hw x)

end

end AnalyticNumberTheory.LargeSieve
