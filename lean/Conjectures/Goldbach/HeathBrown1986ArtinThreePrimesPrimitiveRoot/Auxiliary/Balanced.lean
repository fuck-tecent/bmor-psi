import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.BalancedDef
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.BalancedSieve
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.BalancedWindow
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.RankOne

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/Balanced.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

/-!
# The balanced semiprime error

If q is below H raised to 1/2 − 2 δ, then p = 4 q r + 1 is already
small enough to discard by counting all integers. Otherwise q lies in a
short interval of exponents. Sieving r and 4 q r + 1 for each such q and
summing the reciprocal primes gives an arbitrarily small proportion of
the sieve mass.
-/

noncomputable section
namespace HBFixedSieve
open Finset Filter

namespace Balanced

private def cutoff (H q : ℕ) : ℕ := ⌈(H : ℝ) / q⌉₊

private lemma cutoff_bound {H q : ℕ} {δ : ℝ} (hH : 1 < H) (hd : δ ≤ 1/8)
    (hq : q ∈ window H δ) :
    (H : ℝ)^((1 : ℝ)/4) ≤ (cutoff H q : ℝ) ∧
      (cutoff H q : ℝ) ≤ 2 * ((H : ℝ)/q) := by
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH.le
  obtain ⟨hq', _, hqu⟩ := mem_filter.mp hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (Nat.prime_of_mem_primesLE hq').pos
  have hlow : (H : ℝ)^((1 : ℝ)/4) ≤ (H : ℝ)/q := by
    rw [le_div_iff₀ hq0]
    calc
      _ ≤ (H : ℝ)^((1 : ℝ)/4) * (H : ℝ)^((1 : ℝ)/2 + δ) :=
        mul_le_mul_of_nonneg_left hqu (by positivity)
      _ = (H : ℝ)^((1 : ℝ)/4 + (1/2 + δ)) := by rw [← Real.rpow_add (by positivity)]
      _ ≤ (H : ℝ)^((1 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hH1 (by linarith)
      _ = _ := Real.rpow_one _
  have hdiv : 1 ≤ (H : ℝ)/q := (Real.one_le_rpow hH1 (by norm_num)).trans hlow
  refine ⟨hlow.trans (Nat.le_ceil _), ?_⟩
  unfold cutoff
  linarith only [hdiv, Nat.ceil_lt_add_one (by positivity : 0 ≤ (H : ℝ)/q)]

private lemma pair_window_bound {δ : ℝ} (hd : δ ≤ 1/8) :
    ∀ᶠ H : ℕ in atTop, ∀ q ∈ window H δ,
      ((pairs (4*q) (cutoff H q)).card : ℝ) ≤ 262720 * mass H * (1 / q) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp pairs_bound
  have ht : Tendsto (fun H : ℕ => (H : ℝ) ^ ((1 : ℝ)/4)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/4)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (N₀ : ℝ), eventually_gt_atTop 1] with H h0 hH
  intro q hq
  let N := cutoff H q
  obtain ⟨hlo, hhi⟩ := cutoff_bound hH hd hq
  have hN : N₀ ≤ N := by exact_mod_cast h0.trans hlo
  have hq' := Nat.prime_of_mem_primesLE (mem_filter.mp hq).1
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq'.pos
  have hH1 : (1 : ℝ) < H := by exact_mod_cast hH
  have hH0 := zero_lt_one.trans hH1
  have hL := Real.log_pos hH1
  have hcomp : (Real.log H)^2 ≤ 16 * (Real.log N)^2 := by
    have hl := Real.log_le_log (by positivity) hlo
    rw [Real.log_rpow hH0] at hl
    have h4 : Real.log H ≤ 4 * Real.log N := by unfold N; linarith only [hl]
    exact (pow_le_pow_left₀ hL.le h4 2).trans_eq (by ring)
  let R : ℝ := (pairs (4*q) N).card
  have hbound : R * (Real.log H)^2 ≤ 262720 * ((H : ℝ) / q) := by
    calc
      _ ≤ R * (16 * (Real.log N)^2) := mul_le_mul_of_nonneg_left hcomp (by unfold R; positivity)
      _ = 16 * (R * (Real.log N)^2) := by ring
      _ ≤ 16 * (8210 * N) := mul_le_mul_of_nonneg_left (hN₀ N hN q hq') (by norm_num)
      _ ≤ _ := by unfold N; linarith only [hhi]
  calc
    R ≤ 262720 * ((H : ℝ) / q) / (Real.log H)^2 := (le_div_iff₀ (by positivity)).mpr hbound
    _ = _ := by unfold mass; ring

private def early (H : ℕ) (δ : ℝ) : Finset ℕ :=
  Icc 1 ⌊5 * (H : ℝ)^(1 - δ)⌋₊

private def late (H q : ℕ) : Finset ℕ :=
  (pairs (4*q) (cutoff H q)).image (fun r => 4*q*r + 1)

private lemma cover {H : ℕ} {δ : ℝ} (hH : 1 < H) (hd : δ ≤ 1/8) :
    balanced H δ ⊆ early H δ ∪ (window H δ).biUnion (late H) := by
  classical
  intro p hp
  obtain ⟨hpI, hpP, q, r, hq, hr, hqr, hr', rfl⟩ := mem_filter.mp hp
  obtain ⟨hp2, hpH⟩ := mem_Icc.mp hpI
  have hqo := hq.pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqo
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH.le
  by_cases hsmall : (q : ℝ) < (H : ℝ) ^ ((1 : ℝ)/2 - 2*δ)
  · apply mem_union_left
    refine mem_Icc.mpr ⟨by omega, Nat.le_floor ?_⟩
    have hmul : (q : ℝ) * r ≤ (H : ℝ) ^ (1 - δ) := by
      calc
        _ ≤ (H : ℝ)^((1 : ℝ)/2 - 2*δ) * (H : ℝ)^((1 : ℝ)/2 + δ) :=
          mul_le_mul hsmall.le hr'.le (Nat.cast_nonneg _) (by positivity)
        _ = _ := by
          rw [← Real.rpow_add (by positivity)]
          congr 1
          ring
    have hge : 1 ≤ (H : ℝ) ^ (1 - δ) := Real.one_le_rpow hH1 (by linarith)
    push_cast
    linarith only [hmul, hge]
  apply mem_union_right
  have hqrH : q*r ≤ H := by
    have h4 : 4*q*r = 4*(q*r) := Nat.mul_assoc _ _ _
    omega
  have hqH : q ≤ H := (Nat.le_mul_of_pos_right q hr.pos).trans hqrH
  have hwin : q ∈ window H δ := mem_filter.mpr
    ⟨Nat.mem_primesLE.mpr ⟨hqH, hq⟩, le_of_not_gt hsmall,
      (show (q : ℝ) ≤ r by exact_mod_cast hqr).trans hr'.le⟩
  have hrN : r ≤ cutoff H q := by
    have hdiv : (r : ℝ) ≤ (H : ℝ)/q := by
      rw [le_div_iff₀ hq0, mul_comm]
      exact_mod_cast hqrH
    exact_mod_cast hdiv.trans (Nat.le_ceil _)
  exact mem_biUnion.mpr ⟨q, hwin, mem_image.mpr
    ⟨r, mem_filter.mpr ⟨mem_Icc.mpr ⟨hr.two_le, hrN⟩, hr, hpP⟩, rfl⟩⟩

theorem bound {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1/8) :
    ∀ᶠ H : ℕ in atTop, ((balanced H δ).card : ℝ) ≤
      5 * (H : ℝ) ^ (1 - δ) + 16814080 * δ * mass H := by
  have ht : Tendsto (fun H : ℕ => Real.log H) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (1/δ), eventually_gt_atTop 1,
    pair_window_bound hd] with H h0 hH hpair
  have hlog : 1 ≤ δ * Real.log H := by
    rw [mul_comm]
    exact (div_le_iff₀ hδ).mp h0
  have hm : 0 ≤ mass H := by unfold mass; positivity
  have hearly : ((early H δ).card : ℝ) ≤ 5 * (H : ℝ) ^ (1 - δ) := by
    simp only [early, Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.floor_le (by positivity)
  have hlate : (((window H δ).biUnion (late H)).card : ℝ) ≤ 16814080 * δ * mass H := by
    calc
      _ ≤ ∑ q ∈ window H δ, ((late H q).card : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ q ∈ window H δ, 262720 * mass H * (1 / q) := by
        apply sum_le_sum
        intro q hq
        exact (Nat.cast_le.mpr card_image_le).trans (hpair q hq)
      _ = 262720 * mass H * (∑ q ∈ window H δ, (1 : ℝ) / q) := (mul_sum ..).symm
      _ ≤ 262720 * mass H * (64 * δ) :=
        mul_le_mul_of_nonneg_left (window_le hH hd hlog) (by positivity)
      _ = _ := by ring
  have hcard := (card_le_card (cover hH hd)).trans (card_union_le _ _)
  exact (show ((balanced H δ).card : ℝ) ≤ ((early H δ).card : ℝ) +
    (((window H δ).biUnion (late H)).card : ℝ) by exact_mod_cast hcard).trans (add_le_add hearly hlate)

end Balanced

theorem balanced_small (ε : ℝ) (he : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ᶠ H : ℕ in atTop, ((balanced H δ).card : ℝ) ≤ ε * mass H := by
  refine ⟨min (1/8) (ε / 33628160), by positivity, ?_⟩
  intro δ hδ hd
  obtain ⟨hd1, hd2⟩ := le_min_iff.mp hd
  have hcoeff : 16814080 * δ ≤ ε / 2 := by linarith only [hd2]
  filter_upwards [Balanced.bound hδ hd1, eventually_const_rpow_le_mass 5
    (θ := 1 - δ) (by linarith) (ε / 2) (by positivity)] with H hbound hsmall
  have hm : 0 ≤ mass H := by unfold mass; positivity
  exact hbound.trans ((add_le_add hsmall (mul_le_mul_of_nonneg_right hcoeff hm)).trans_eq
    (by ring))

end HBFixedSieve
