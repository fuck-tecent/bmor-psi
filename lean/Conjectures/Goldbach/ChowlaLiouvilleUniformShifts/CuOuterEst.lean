import Conjectures.Goldbach.ChowlaTypicalLiouvilleCancellation

/-!
SPDX-License-Identifier: Apache-2.0
The divisor estimates are due to the Goldbach-Proofs contributors in
ChowlaTypicalLiouvilleCancellation. The separation into small and large
common divisors follows KcRadicalChowlaLiouville. Here the modulus D
only divides H, and the cutoff is reduced by four to accommodate the
unequal endpoints of the shifted sum.
-/

open Finset Filter
open scoped Classical
noncomputable section
namespace CU.Outer

private lemma cut_exists (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop,
      let L := Real.log (H : ℝ)
      ∃ G : ℕ, 1 ≤ G ∧
        (∀ g : ℕ, g ≤ G → 4 * (g : ℝ) ≤ Real.exp (L ^ (3 / 5 : ℝ))) ∧
        (H : ℝ) / Real.sqrt (G : ℝ) * Real.exp (16 * Real.sqrt L) ≤ δ * H ∧
        (4 * (H : ℝ) / L ^ 14) * (64 * L) ≤ δ * H := by
  have hl : Tendsto (fun H : ℕ => Real.log (H : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ha := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/10)).comp hl
  have hb := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/5)).comp hl
  filter_upwards [hl.eventually_ge_atTop 1, hl.eventually_ge_atTop (256/δ),
      ha.eventually_ge_atTop 64, hb.eventually_ge_atTop 8,
      hb.eventually_ge_atTop (16/δ)] with H hL hLδ hA hB hBδ
  let L := Real.log (H : ℝ)
  let B := L ^ (3/5 : ℝ)
  change 1 ≤ L at hL
  change 256 / δ ≤ L at hLδ
  change 64 ≤ L ^ (1/10 : ℝ) at hA
  change 8 ≤ B at hB
  change 16 / δ ≤ B at hBδ
  have hL0 : 0 < L := by linarith
  let G := ⌊Real.exp B / 4⌋₊
  have hG : Real.exp B / 8 ≤ (G:ℝ) := by
    have h := Nat.lt_floor_add_one (Real.exp B / 4)
    change Real.exp B / 4 < (G:ℝ) + 1 at h
    linarith [Real.add_one_le_exp B]
  have hG1 : 1 ≤ G := by
    have : (1:ℝ) ≤ (G:ℝ) := by linarith [Real.add_one_le_exp B]
    exact_mod_cast this
  refine ⟨G, hG1, ?_, ?_, ?_⟩
  · intro g hg
    have h : (g:ℝ) ≤ Real.exp B / 4 :=
      (Nat.cast_le.mpr hg).trans (Nat.floor_le (by positivity))
    change 4 * (g:ℝ) ≤ Real.exp B
    linarith
  · have hs : Real.exp (B / 2) / 4 ≤ Real.sqrt (G : ℝ) := by
      apply (Real.le_sqrt (by positivity) (by positivity)).mpr
      rw [div_pow, ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (B / 2) = B by push_cast; ring]
      linarith [Real.exp_pos B]
    have hlb : 16 * Real.sqrt L ≤ B / 4 := by
      rw [Real.sqrt_eq_rpow]
      have h := mul_le_mul_of_nonneg_left hA (Real.rpow_nonneg hL0.le (1/2:ℝ))
      rw [← Real.rpow_add hL0, show (1:ℝ)/2 + 1/10 = 3/5 by norm_num] at h
      unfold B
      linarith
    have hrat : Real.exp (16 * Real.sqrt L) / Real.sqrt (G:ℝ) ≤ δ := by
      calc Real.exp (16 * Real.sqrt L) / Real.sqrt (G:ℝ)
          ≤ Real.exp (16 * Real.sqrt L) / (Real.exp (B / 2) / 4) :=
            div_le_div_of_nonneg_left (Real.exp_nonneg _) (by positivity) hs
        _ = 4 * Real.exp (16 * Real.sqrt L - B / 2) := by rw [Real.exp_sub]; ring
        _ ≤ 4 * Real.exp (-(B / 4)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
        _ ≤ δ := by
            rw [Real.exp_neg, ← div_eq_mul_inv, div_le_comm₀ (Real.exp_pos _) hδ]
            rw [show 16 / δ = 4 * (4 / δ) by ring] at hBδ
            linarith [Real.add_one_le_exp (B / 4)]
    calc (H : ℝ) / Real.sqrt (G : ℝ) * Real.exp (16 * Real.sqrt L)
        = Real.exp (16 * Real.sqrt L) / Real.sqrt (G:ℝ) * H := by ring
      _ ≤ δ * H := mul_le_mul_of_nonneg_right hrat (Nat.cast_nonneg H)
  · have h : 256 / L ^ 13 ≤ δ := by
      rw [div_le_comm₀ (by positivity) hδ]
      exact hLδ.trans (le_self_pow₀ hL (by decide))
    calc (4 * (H : ℝ) / L ^ 14) * (64 * L)
        = 256 / L ^ 13 * H := by field_simp; ring
      _ ≤ δ * H := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg H)

theorem divisor_est (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop,
      let L := Real.log (H : ℝ)
      ∀ (D : ℕ), D ∣ H → ∀ F : ℕ → ℝ,
        (∀ g ∈ D.divisors, |F g| ≤ ((H / g : ℕ) : ℝ)) →
        (∀ g ∈ D.divisors, 4 * (g : ℝ) ≤ Real.exp (L ^ (3 / 5 : ℝ)) →
          |F g| ≤ 4 * ((H / g : ℕ) : ℝ) / L ^ 14) →
        |∑ g ∈ D.divisors, F g| ≤ δ * H + δ * H := by
  filter_upwards [eventually_ge_atTop 16, cut_exists δ hδ] with H hH hcut
  intro L D hD F hF hF'
  obtain ⟨G,hG,hsmall,htail,hmain⟩ := hcut
  have hsub : D.divisors ⊆ H.divisors := by
    intro g hg
    exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp hg).1 hD, by omega⟩
  rw [← sum_filter_add_sum_filter_not D.divisors (fun g => g ≤ G)]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · calc |∑ g ∈ D.divisors.filter (fun g => g ≤ G), F g|
        ≤ ∑ g ∈ D.divisors.filter (fun g => g ≤ G),
            (4 * (H:ℝ) / L ^ 14) * (1 / (g:ℝ)) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun g hg => ?_)
          obtain ⟨hd,hgG⟩ := mem_filter.mp hg
          have hg0 : 0 < g := Nat.pos_of_mem_divisors hd
          have hdiv : ((H / g : ℕ) : ℝ) ≤ (H:ℝ) / g :=
            (le_div_iff₀ (Nat.cast_pos.mpr hg0)).mpr (by exact_mod_cast Nat.div_mul_le_self H g)
          refine (hF' g hd (hsmall g hgG)).trans ?_
          calc 4 * ((H / g : ℕ) : ℝ) / L ^ 14
              ≤ 4 * ((H:ℝ) / g) / L ^ 14 :=
                div_le_div_of_nonneg_right (by gcongr) (by positivity)
            _ = 4 * (H:ℝ) / L ^ 14 * (1 / (g:ℝ)) := by ring
      _ ≤ ∑ g ∈ H.divisors, (4 * (H:ℝ) / L ^ 14) * (1 / (g:ℝ)) :=
          sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans hsub) fun _ _ _ => by positivity
      _ ≤ δ * H := by
          rw [← Finset.mul_sum]
          exact (mul_le_mul_of_nonneg_left
            (ChowlaLiouvilleTop.sum_all_divisors_inv_le H hH) (by positivity)).trans hmain
  · calc |∑ g ∈ D.divisors.filter (fun g => ¬ g ≤ G), F g|
        ≤ ∑ g ∈ D.divisors.filter (fun g => ¬ g ≤ G), ((H / g : ℕ) : ℝ) :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun g hg => hF g (mem_filter.mp hg).1)
      _ ≤ ∑ g ∈ H.divisors.filter (fun g => G < g), ((H / g : ℕ) : ℝ) := by
          refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
          intro g hg
          obtain ⟨hd,hgG⟩ := mem_filter.mp hg
          exact mem_filter.mpr ⟨hsub hd, lt_of_not_ge hgG⟩
      _ ≤ δ * H :=
          (ChowlaLiouvilleTop.sum_gcd_tail_liouville_bound H G hH hG).trans htail

end CU.Outer
