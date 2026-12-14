import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.SieveCharacter

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/Cstar.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

open Dyadic2k.P3star.ForBaseTwo

/-!
# The twin prime product away from 30

We use the unconditional product results of logtrusoul in
`Dyadic2kLitP3starUpperSieveGrh.Proof1` (Apache-2.0, 8332c4292).
The factors at 3 and 5 multiply to 45/64.
-/

noncomputable section
namespace HBFixedSieve

open Filter Dyadic2k.P3star

def Cstar : ℝ := (64 / 45) * twinConstant

theorem Cstar_pos : 0 < Cstar := mul_pos (by norm_num) twinConstant_pos

private lemma twin_first_factors :
    ∏ p ∈ Finset.range 7, twinFactor p = 45 / 64 := by
  norm_num [Finset.prod_range_succ, twinFactor, twinDefect]

private lemma twin_split {n : ℕ} (hn : 7 ≤ n) :
    (64 / 45 : ℝ) * ∏ p ∈ Finset.range (n + 1), twinFactor p =
      ∏ p ∈ (Finset.Icc 7 n).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1)^2) := by
  have hu : Finset.range (n + 1) = Finset.range 7 ∪ Finset.Icc 7 n := by
    ext p
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
    omega
  have hd : Disjoint (Finset.range 7) (Finset.Icc 7 n) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    exact (Finset.mem_range.mp hp).not_ge (Finset.mem_Icc.mp hp').1
  rw [hu, Finset.prod_union hd, twin_first_factors, ← mul_assoc,
    show (64 / 45 : ℝ) * (45 / 64) = 1 by norm_num, one_mul, Finset.prod_filter]
  refine Finset.prod_congr rfl fun p hp => ?_
  have h2 : 2 < p := lt_of_lt_of_le (by decide) (Finset.mem_Icc.mp hp).1
  by_cases h : p.Prime <;> simp [twinFactor, twinDefect, h2, h]

theorem Cstar_limit :
    Tendsto (fun n : ℕ => ∏ p ∈ (Finset.Icc 7 n).filter Nat.Prime,
      (1 - 1 / ((p : ℝ) - 1)^2)) atTop (nhds Cstar) := by
  have h := twinFactor_multipliable.hasProd.tendsto_prod_nat.comp
    (tendsto_add_atTop_nat 1)
  exact (h.const_mul (64 / 45 : ℝ)).congr' ((eventually_ge_atTop 7).mono fun _ hn => twin_split hn)

end HBFixedSieve
