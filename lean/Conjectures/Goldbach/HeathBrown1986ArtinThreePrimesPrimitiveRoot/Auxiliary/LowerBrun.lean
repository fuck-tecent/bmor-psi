import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.LowerDefs

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/LowerBrun.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

open Dyadic2k.P3star.ForBaseTwo
open Dyadic2k.RI.ForBaseTwo

/-!
A Brun sieve restricted to the odd primes above five.
Adapted from logtrusoul's Dyadic2kLitRiNarrowStripSieve.RI.SmallPrimeSieve
and AuxiliaryCutoff (Apache-2.0).
-/

noncomputable section
namespace HBFixedSieve
open Dyadic2k.RI Filter Finset

private theorem lower_density_bounds {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    0 ≤ 1 / ((p : ℝ) - 1) ∧ 1 / ((p : ℝ) - 1) ≤ 1 / 2 := by
  have hp3 : (3 : ℕ) ≤ p := by
    by_contra! hlt
    have heq : p = 2 := by have h := hp.two_le; omega
    exact (by decide : ¬ Odd (2 : ℕ)) (heq ▸ hodd)
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hpos : 0 < (p : ℝ) - 1 := by linarith
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

private theorem lower_brun_weights (e : ℝ) (he : 0 < e) :
    ∃ M : ℕ, 0 < M ∧ ∀ (z U : ℕ), 2 ≤ z → z ^ M ≤ U →
      ∀ S : Finset ℕ, S ⊆ oddPrimesUpTo z →
      ∃ lower upper : ArithmeticFunction ℝ,
        (∀ n, ¬ (Odd n ∧ n ≤ U) → lower n = 0 ∧ upper n = 0) ∧
        (∀ n, |lower n| ≤ 1 ∧ |upper n| ≤ 1) ∧
        (∀ n p, p ∈ n.primeFactors → p ∉ S → lower n = 0 ∧ upper n = 0) ∧
        (∀ m, m ≠ 0 → divisorSum lower m ≤ sieveSetIndicator S m ∧
          sieveSetIndicator S m ≤ divisorSum upper m) ∧
        let V := ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1))
        V * (1 - e * Real.exp e) ≤ oddTotientMass U lower ∧
          oddTotientMass U upper ≤ V * Real.exp e ∧ V ≤ oddTotientMass U upper ∧
          oddTotientMass U lower ≤ oddTotientMass U upper := by
  classical
  obtain ⟨C, hC, hDensity⟩ := primePresieveBlock_uniform_density
  obtain ⟨L, hL⟩ := brun_tail_arbitrarily_small C e hC he
  refine ⟨8 * (L + 1), by omega, ?_⟩
  intro z U hz hzU S hS
  let P := fun j => primePresieveBlock z j ∩ S
  have hsub (j) : P j ⊆ primePresieveBlock z j := inter_subset_left
  let r : Fin (FareyBrun.blockCount z) → ℕ := fun j => L + j.val
  let B : Fin (FareyBrun.blockCount z) → ℝ := fun j => FareyBrun.edge z j.val
  have hz1 : 1 ≤ z := by omega
  have hpr (j : Fin (FareyBrun.blockCount z)) (p : ℕ) (hp : p ∈ P j) : p.Prime ∧ Odd p :=
    (mem_filter.mp (mem_filter.mp (hsub j hp)).1).2
  have hd : Pairwise fun i j => Disjoint (P i) (P j) :=
    fun i j hij => (primePresieveBlock_disjoint hz1 hij).mono (hsub i) (hsub j)
  have hcover : univ.biUnion P = S := by
    ext p
    constructor
    · intro hp
      obtain ⟨j, _, hj⟩ := mem_biUnion.mp hp
      exact (mem_inter.mp hj).2
    · intro hp
      have hpz := hS hp
      rw [← primePresieveBlock_cover hz] at hpz
      obtain ⟨j, hj, hpj⟩ := mem_biUnion.mp hpz
      exact mem_biUnion.mpr ⟨j, hj, mem_inter.mpr ⟨hpj, hp⟩⟩
  have hDensityS (j) : (∑ p ∈ P j, 1 / ((p : ℝ) - 1)) ≤ C := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (hsub j) ?_) (hDensity z hz j)
    intro p hp _
    have hpp := (mem_filter.mp (mem_filter.mp hp).1).2.1
    exact (lower_density_bounds hpp (mem_filter.mp (mem_filter.mp hp).1).2.2).1
  have hB (j : Fin (FareyBrun.blockCount z)) : 1 ≤ B j := Real.one_le_exp_iff.mpr
    (div_nonneg (Real.log_natCast_nonneg z) (by positivity))
  have hBp (j : Fin (FareyBrun.blockCount z)) (p : ℕ) (hp : p ∈ P j) : (p : ℝ) ≤ B j :=
    (mem_filter.mp (hsub j hp)).2.2
  have hbudget : (∏ j, B j ^ (2 * r j + 1)) ≤ (U : ℝ) := by
    calc
      _ ≤ (z : ℝ) ^ (8 * ((L : ℝ) + 1)) :=
        brun_geometric_budget z (by exact_mod_cast hz1) L (FareyBrun.blockCount z)
      _ = ((z ^ (8 * (L + 1)) : ℕ) : ℝ) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast]
        push_cast
        rfl
      _ ≤ _ := by exact_mod_cast hzU
  have hTail := hL _ P (fun p => 1 / ((p : ℝ) - 1))
    (fun j p hp => lower_density_bounds (hpr j p hp).1 (hpr j p hp).2) hDensityS
  refine ⟨brunLowerWeight P r, brunUpperWeight P r,
    brunWeights_supported P r hpr hd U B hB hBp hbudget, ?_, ?_, ?_, ?_⟩
  · intro n
    exact ⟨brunLowerWeight_abs_le_one P r (fun j p hp => (hpr j p hp).1) hd n,
      brunBlockWeight_abs_le_one P _ (fun j p hp => (hpr j p hp).1) hd n⟩
  · intro n p hp hnot
    exact brunWeights_primeSupport P r (fun j p hp => (hpr j p hp).1) hp (fun h => hnot (hcover ▸ h))
  · intro m hm
    have h := brunWeights_pointwise P r (fun j p hp => (hpr j p hp).1) hm
    have hI : (∀ j p, p ∈ P j → ¬ p ∣ m) ↔ ∀ p ∈ S, ¬ p ∣ m := by
      constructor
      · intro h p hp
        obtain ⟨j, _, hpj⟩ := mem_biUnion.mp (hcover.symm ▸ hp)
        exact h j p hpj
      · intro h j p hp
        exact h p (hcover ▸ mem_biUnion.mpr ⟨j, mem_univ _, hp⟩)
    unfold sieveSetIndicator
    split at h
    · rename_i hzero
      rw [ite_eq_left (hI.mp hzero)]
      exact h
    · rename_i hzero
      rw [ite_eq_right (fun x => hzero (hI.mpr x))]
      exact h
  · have h := brunWeights_totient_bounds P r hpr hd U B hB hBp hbudget e hTail
    have heq : (∏ j, ∏ p ∈ P j, (1 - 1 / ((p : ℝ) - 1))) =
        ∏ p ∈ S, (1 - 1 / ((p : ℝ) - 1)) := by
      rw [← prod_biUnion (fun i _ j _ hne => hd hne), hcover]
    simpa only [heq] using h

theorem exists_lower_brun :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 100000 ∧
      ∀ᶠ k : ℕ in atTop, ∃ sL sU, LowerBrun η k sL sU := by
  obtain ⟨M, hM, hSmall⟩ := lower_brun_weights (1 / 100000) (by norm_num)
  let η := (1 / 200000) / (M : ℝ)
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hη : 0 < η := div_pos (by norm_num) hM0
  have heta : η < 1 / 100000 :=
    (div_le_self (by norm_num : (0 : ℝ) ≤ 1 / 200000) hM1).trans_lt (by norm_num)
  refine ⟨η, hη, heta, ?_⟩
  filter_upwards [(dyadicFloorPower_tendsto hη).eventually_ge_atTop (2 : ℕ),
    dyadicCast_tendsto_atTop.eventually_ge_atTop (1 : ℝ)] with k hk hH
  let H : ℝ := (2 ^ k : ℕ)
  have hpow : dyadicFloorPower η k ^ M ≤ lowerA k := by
    apply (Nat.le_floor_iff (by positivity)).mpr
    change (↑(⌊H ^ η⌋₊ ^ M) : ℝ) ≤ H ^ (1 / 100000 : ℝ)
    rw [Nat.cast_pow]
    calc
      _ ≤ (H ^ η) ^ M := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) _
      _ = H ^ (1 / 200000 : ℝ) := by
        rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ H)]
        dsimp [η]
        rw [div_mul_cancel₀ _ hM0.ne']
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hH (by norm_num)
  have hsub : lowerP η k ⊆ oddPrimesUpTo (dyadicFloorPower η k) := by
    simp only [lowerP, largeRosserPrimes, Nat.add_sub_cancel]
    exact sdiff_subset
  obtain ⟨f, g, hs, hb, hpr, hp, hl, hu, hv, hm⟩ := hSmall _ _ hk hpow _ hsub
  refine ⟨f, g, hs, hb, ?_, ?_, hp, hl, hu, hv, hm⟩
  · intro n hn p hpn
    by_contra hnot
    exact hn (hpr n p hpn hnot).1
  · intro n hn p hpn
    by_contra hnot
    exact hn (hpr n p hpn hnot).2

end HBFixedSieve
