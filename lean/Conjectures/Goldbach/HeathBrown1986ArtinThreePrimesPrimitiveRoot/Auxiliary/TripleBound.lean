import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.TripleDef
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.TripleFibers

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/TripleBound.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

/-!
# The mass of the prime triples in the switched sieve

The first two prime exponents determine a cell in the triangle. We use the
whole fiber above this cell, including all smaller choices of the third
prime. This counts every ordered triple and permits repeated prime factors.
-/

noncomputable section
namespace HBFixedSieve
open Filter

namespace Triples

private theorem choose_bin {H p : ℕ} (hL : 0 < Real.log H) (hp : p.Prime)
    (hlo : 1/4 * Real.log H ≤ Real.log p) : ∃ i : ℕ, p ∈ bin H i := by
  let y := Real.log p / Real.log H
  have hy : 1/4 ≤ y := (le_div_iff₀ hL).mpr hlo
  let x := (y - 1/4) / width
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hy) width_pos.le
  have h₁ : (⌊x⌋₊ : ℝ) * width ≤ y - 1/4 :=
    (le_div_iff₀ width_pos).mp (Nat.floor_le hx)
  have h₂ : y - 1/4 < ((⌊x⌋₊ : ℝ) + 1) * width :=
    (div_lt_iff₀ width_pos).mp (Nat.lt_floor_add_one x)
  refine ⟨⌊x⌋₊, mem_bin.mpr ⟨hp, (le_div_iff₀ hL).mp ?_, (div_le_iff₀ hL).mp ?_⟩⟩
  · change edge ⌊x⌋₊ ≤ y
    unfold edge
    linarith
  · change y ≤ edge (⌊x⌋₊ + 1)
    rw [edge_succ]
    unfold edge
    linarith

private theorem triple_cover {H : ℕ} (hH : 1 < H) (m : ℕ) (hm : m = 100000) :
    tripleSet H ⊆ (Finset.range (m + 1)).biUnion fun i =>
      (Finset.range (m - i + 1)).biUnion fun j => slab H i j := by
  rintro ⟨a, b, c⟩ ht
  obtain ⟨ha, hb, hc, ha', hb', hc', hprod⟩ := mem_tripleSet.mp ht
  have hH' : (1 : ℝ) < H := by exact_mod_cast hH
  have h₀ := zero_lt_one.trans hH'
  have hL := Real.log_pos hH'
  have hmin (p : ℕ) (hp : (H : ℝ) ^ ((1 : ℝ)/4) ≤ p) :
      1/4 * Real.log H ≤ Real.log p := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos h₀ _) hp
    rwa [Real.log_rpow h₀] at h
  obtain ⟨i, hi⟩ := choose_bin hL ha (hmin a ha')
  obtain ⟨j, hj⟩ := choose_bin hL hb (hmin b hb')
  have ha₀ : 0 < (a : ℝ) := Nat.cast_pos.mpr ha.pos
  have hb₀ : 0 < (b : ℝ) := Nat.cast_pos.mpr hb.pos
  have hc₀ : 0 < (c : ℝ) := Nat.cast_pos.mpr hc.pos
  push_cast at hprod
  have hmax : Real.log a + Real.log b + Real.log c ≤ Real.log H := by
    rw [← Real.log_mul ha₀.ne' hb₀.ne', ← Real.log_mul (by positivity) hc₀.ne']
    exact Real.log_le_log (by positivity) (hprod.trans (by linarith))
  have he : edge i + edge j ≤ 3/4 := by
    apply le_of_mul_le_mul_right _ hL
    rw [add_mul]
    linarith [(mem_bin.mp hi).2.1, (mem_bin.mp hj).2.1, hmin c hc']
  have hij : i + j ≤ 100000 := by
    have h : (i : ℝ) + j ≤ 100000 := by
      unfold edge width at he
      linarith
    exact_mod_cast h
  refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega),
    Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by omega), ?_⟩⟩
  refine Finset.mem_biUnion.mpr ⟨a, hi, Finset.mem_biUnion.mpr ⟨b, hj,
    Finset.mem_image.mpr ⟨c, ?_, rfl⟩⟩⟩
  refine (mem_primes (cutoff_pos h₀ ha hb).le).mpr ⟨hc, ?_⟩
  unfold cutoff limit
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact hprod

theorem triple_sum {H : ℕ} (hH : 1 < H) :
    ((tripleSet H).card : ℝ) ≤ ∑ i ∈ Finset.range (100000 + 1),
      ∑ j ∈ Finset.range (100000 - i + 1), ((slab H i j).card : ℝ) := by
  have h : (tripleSet H).card ≤ ∑ i ∈ Finset.range (100000 + 1),
      ∑ j ∈ Finset.range (100000 - i + 1), (slab H i j).card := by
    refine (Finset.card_le_card (triple_cover hH 100000 rfl)).trans ?_
    exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)
  exact_mod_cast h

end Triples

open Triples

theorem triple_bound : ∀ᶠ H : ℕ in atTop,
    ((tripleSet H).card : ℝ) ≤ 6 * (1485/10000 : ℝ) * ((H : ℝ)/4) / Real.log H := by
  filter_upwards [eventually_gt_atTop (1 : ℕ), slab_bound] with H hH hslab
  let C := slack ^ 4 * limit H / Real.log H
  have hL := Real.log_natCast_nonneg H
  have hC : 0 ≤ C := div_nonneg
    (mul_nonneg (pow_nonneg slack_pos.le _) (limit_nonneg H)) hL
  calc
    _ ≤ ∑ i ∈ Finset.range (100000 + 1),
        ∑ j ∈ Finset.range (100000 - i + 1), ((slab H i j).card : ℝ) := triple_sum hH
    _ ≤ ∑ i ∈ Finset.range (100000 + 1),
        ∑ j ∈ Finset.range (100000 - i + 1), C * width ^ 2 * upper i j := by
      refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
      have hi' := Finset.mem_range.mp hi
      have hj' := Finset.mem_range.mp hj
      exact hslab i j (by omega)
    _ = C * (width ^ 2 * (∑ i ∈ Finset.range (100000 + 1),
        ∑ j ∈ Finset.range (100000 - i + 1), upper i j)) := by
      simp only [← Finset.mul_sum, mul_assoc]
    _ ≤ C * (888 / 1000) := mul_le_mul_of_nonneg_left mesh_total hC
    _ = (slack ^ 4 * (1001 / 1000) * (888 / 1000)) * ((H : ℝ)/4) / Real.log H := by
      unfold C limit
      ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num [slack]) (by positivity)) hL

end HBFixedSieve
