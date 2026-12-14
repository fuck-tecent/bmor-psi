import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.SieveTheory.LiLiuFouvryG9SmallOutput

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.SieveTheory.LiLiuFouvryG9SmallOutputPrime (cached migration snapshot).
Adapted for Goldbach Proofs.
-/

noncomputable section
open Finset Filter
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF
namespace MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

theorem fouvryG9PrimeOutput_coprime {N r : ℕ} {z : ℝ}
    (hr : r.Prime) (hz : z ≤ (r : ℝ)) :
    r.Coprime ((fouvryG9SievePrimes N z).prod id) := by
  rw [Nat.coprime_prod_right_iff]
  intro p hp
  obtain ⟨hpp,_,hpz⟩ := (fouvryG9SievePrimes_mem N p z).mp hp
  change r.Coprime p
  rw [Nat.coprime_comm, hpp.coprime_iff_not_dvd]
  intro hd
  have he : r = p := (hr.dvd_iff_eq hpp.ne_one).mp hd
  subst r
  linarith

theorem fouvryG9PrimeOutput_indicator (N r : ℕ) (z : ℝ) :
    (if r.Prime then (1 : ℝ) else 0) ≤
      (if r.Coprime ((fouvryG9SievePrimes N z).prod id) then 1 else 0) +
      (if (r : ℝ) < z then 1 else 0) := by
  by_cases hs : (r : ℝ) < z
  · simp only [if_pos hs]
    split_ifs <;> norm_num
  · by_cases hp : r.Prime
    · have hc := fouvryG9PrimeOutput_coprime (N := N) hp (le_of_not_gt hs)
      simp only [if_pos hp, if_pos hc, if_neg hs, add_zero, le_refl]
    · simp only [if_neg hp,if_neg hs,add_zero]
      split_ifs <;> norm_num

end MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig
