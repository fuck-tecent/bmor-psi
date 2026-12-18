import Mathlib
import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.Bound

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 tazocin.
The final logarithm comparison uses the approach of
PortWangSieveS1BaseCountLowerPremise/Prefixes.lean in Goldbach-Proofs,
commit c6a5a42cd0b842eec733443a0beacaa839792dba.
-/

/-!
# Discarding large square divisors in Chen's count

A fixed square q² divides at most N/q² positive integers up to N.
On the permitted range q ≥ N^(9/100), one half power of q pays for
N^(9/200), leaving the summable series of q^(-3/2).
-/

noncomputable section
namespace Wedge717

open Finset Filter
open scoped Classical

def squareCost (N : ℕ) : Finset ℕ :=
  (range N).filter fun p => N-p = 1 ∨ ∃ q : ℕ, (N:ℝ)^(9/100:ℝ) ≤ q ∧ q^2 ∣ N-p

private def squareBases (N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter fun q => (N:ℝ)^(9/100:ℝ) ≤ q

private theorem square_card (N : ℕ) :
    (squareCost N).card ≤ 1 + ∑ q ∈ squareBases N, N / q^2 := by
  let A (q : ℕ) := (Icc 1 (N / q^2)).image (fun m => N - q^2*m)
  have hsub : squareCost N ⊆ {N-1} ∪ (squareBases N).biUnion A := by
    intro p hp
    obtain ⟨hp,h⟩ := mem_filter.mp hp
    have hN := mem_range.mp hp
    rcases h with h | ⟨q,hq,hdiv⟩
    · exact mem_union_left _ (mem_singleton.mpr (by omega))
    have hn : 0 < N-p := by omega
    have hq₀ : 0 < q := by
      by_contra! hq₀
      have : q = 0 := by omega
      simp [this] at hdiv
      omega
    have hq₂ := Nat.le_of_dvd hn hdiv
    have hqN : q ≤ N := by nlinarith [Nat.sub_le N p]
    refine mem_union_right _ (mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨mem_Icc.mpr ⟨hq₀,hqN⟩,hq⟩,?_⟩)
    obtain ⟨m,hm⟩ := hdiv
    have hm₀ : 0 < m := by
      by_contra! hzero
      rw [show m = 0 by omega, mul_zero] at hm
      omega
    refine mem_image.mpr ⟨m,mem_Icc.mpr ⟨hm₀,?_⟩,by omega⟩
    rw [Nat.le_div_iff_mul_le (by positivity : 0 < q^2), mul_comm]
    omega
  calc
    _ ≤ _ := card_le_card hsub
    _ ≤ ({N-1} : Finset ℕ).card + ((squareBases N).biUnion A).card := card_union_le _ _
    _ ≤ _ := by
      rw [card_singleton]
      refine Nat.add_le_add_left (card_biUnion_le.trans ?_) _
      exact sum_le_sum fun q _ => (card_image_le (s := Icc 1 (N / q^2))).trans
        (by simp [Nat.card_Icc])

private theorem square_single {N q : ℕ} (hq : q ∈ squareBases N) :
    ((N/q^2:ℕ):ℝ) * (N:ℝ)^(9/200:ℝ) ≤ (N:ℝ) * (q:ℝ)^(-(3/2:ℝ)) := by
  obtain ⟨hI, h⟩ := mem_filter.mp hq
  have hq₀ : 0 < (q:ℝ) := by exact_mod_cast (mem_Icc.mp hI).1
  have hs : (N:ℝ)^(9/200:ℝ) ≤ (q:ℝ)^(1/2:ℝ) := by
    rw [show (9/200:ℝ) = 9/100 * (1/2) by norm_num, Real.rpow_mul (by positivity)]
    exact Real.rpow_le_rpow (by positivity) h (by norm_num)
  have he : (q:ℝ)^(1/2:ℝ) = (q:ℝ)^2 * (q:ℝ)^(-(3/2:ℝ)) := by
    rw [← Real.rpow_two, ← Real.rpow_add hq₀]
    norm_num
  have hdiv : ((N/q^2:ℕ):ℝ) * (q:ℝ)^2 ≤ N := by
    exact_mod_cast Nat.div_mul_le_self N (q^2)
  refine (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)).trans ?_
  rw [he, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hdiv (by positivity)

theorem square_power_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ((squareCost N).card:ℝ) * (N:ℝ)^(9/200:ℝ) ≤ (N:ℝ) * C := by
  let f (q : ℕ) := (q:ℝ)^(-(3/2:ℝ))
  have hf : Summable f := Real.summable_nat_rpow.mpr (by norm_num)
  have hz (q : ℕ) : 0 ≤ f q := by unfold f; positivity
  refine ⟨1 + ∑' q, f q, add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg hz),?_⟩
  intro N hN
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hs : (N:ℝ)^(9/200:ℝ) ≤ N :=
    (Real.rpow_le_rpow_of_exponent_le hN' (by norm_num : (9:ℝ)/200 ≤ 1)).trans_eq
      (Real.rpow_one _)
  have hcard : ((squareCost N).card : ℝ) ≤
      1 + ∑ q ∈ squareBases N, ((N / q^2:ℕ):ℝ) := by exact_mod_cast square_card N
  refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_
  rw [add_mul, one_mul, sum_mul, mul_add (N:ℝ), mul_one]
  refine add_le_add hs ?_
  calc
    _ ≤ ∑ q ∈ squareBases N, (N:ℝ) * f q := sum_le_sum fun _ hq => square_single hq
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hf.sum_le_tsum _ (fun q _ => hz q)) (by positivity)

/-- A large square factor is negligible even at the scale N / log² N. -/
theorem square_small :
    ∀ᶠ N : ℕ in atTop,
      ((squareCost N).card : ℝ) ≤ ((1/200000000:ℝ) * N) / Real.log N ^ 2 := by
  obtain ⟨C,hC,h⟩ := square_power_bound
  have ho := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 9/200)).bound
    (show (0:ℝ) < 1/200000000 / C by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ho, eventually_gt_atTop 1] with N hn hN
  simp only [Real.rpow_two, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) ((9:ℝ)/200))] at hn
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  rw [le_div_iff₀ (sq_pos_of_pos hl)]
  calc
    _ ≤ ((squareCost N).card : ℝ) * ((1/200000000/C) * (N:ℝ)^(9/200:ℝ)) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans hn) (by positivity)
    _ = (1/200000000/C) * (((squareCost N).card : ℝ) * (N:ℝ)^(9/200:ℝ)) := mul_left_comm _ _ _
    _ ≤ (1/200000000/C) * ((N:ℝ) * C) :=
      mul_le_mul_of_nonneg_left (h N hN.le) (by positivity)
    _ = _ := by field_simp

end Wedge717
end

/- SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 tazocin. -/
namespace Wedge717

open Filter

/-- Large squares and the exceptional complement 1 fit the allocated error. -/
theorem square_bound :
    ∀ᶠ N : ℕ in atTop, ((squareCost N).card:ℝ) ≤ 1/100000000 * WangSieve.H N := by
  filter_upwards [square_small] with N hN
  refine hN.trans ?_
  rw [WangSieve.H, ← mul_div_assoc, ← mul_assoc]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  exact mul_le_mul_of_nonneg_right (by linarith only [WangSieve.sing_half N]) (by positivity)

end Wedge717
