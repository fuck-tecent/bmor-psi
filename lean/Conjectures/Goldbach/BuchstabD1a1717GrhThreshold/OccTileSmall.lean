import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.OccTile
import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.OccMultiplicity

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, PortWangRefinedOccupationAsymptoticUpperPremise/TileSmall.lean.
The last cut has moved to one third.
-/

/-! The two ends of the product interval have negligible mass. -/

open Finset Filter Goldbach.Dyadic2k.HighModulus
open scoped Classical
noncomputable section
namespace OC.Tile

variable {r : ℕ}

private lemma edge_count (g : Fin r → ℕ) (L n : ℕ) {R : ℝ}
    (h₁ : (L:ℝ)^(1 - Grid.step n / 2) ≤ R) (h₂ : (L:ℝ)^(0.7:ℝ) ≤ R) :
    ((shell g L).card:ℝ) ≤ ((retained g L n).card:ℝ) + 2 * R * (r.factorial:ℝ) := by
  let T := shell g L \ retained g L n
  let V := Icc 1 ⌊R⌋₊
  let U := V ∪ V.image (fun m => L - m)
  have hp : ∀ q ∈ T, ∀ i, (q i).Prime := by
    intro q hq i
    have hq' := (mem_filter.mp (mem_sdiff.mp hq).1).1
    exact (mem_filter.mp (Fintype.mem_piFinset.mp hq' i)).2.1
  have hu : ∀ q ∈ T, val q ∈ U := by
    intro q hq
    obtain ⟨hs, hr⟩ := mem_sdiff.mp hq
    have hv := (mem_filter.mp hs).2.1
    by_cases ht : (L:ℝ)^(1 - Grid.step n / 2) ≤ (val q:ℝ)
    · have hlt : (L-val q:ℕ) < (L:ℝ)^(0.7:ℝ) :=
        lt_of_not_ge (fun he => hr (mem_filter.mpr ⟨hs,ht,he⟩))
      exact mem_union_right _ (mem_image.mpr ⟨L-val q, mem_Icc.mpr
        ⟨by omega, Nat.le_floor (hlt.le.trans h₂)⟩, Nat.sub_sub_self hv.le⟩)
    · have hv' : 0 < val q := Finset.prod_pos fun i _ => (hp q hq i).pos
      exact mem_union_left _ (mem_Icc.mpr ⟨hv', Nat.le_floor ((le_of_not_ge ht).trans h₁)⟩)
  have hU : U.card ≤ 2 * ⌊R⌋₊ := by
    refine (card_union_le _ _).trans ((Nat.add_le_add_left card_image_le _).trans ?_)
    simp [V, Nat.card_Icc, two_mul]
  have hc : T.card ≤ 2 * ⌊R⌋₊ * r.factorial :=
    (count_by_val T hp U hu).trans (Nat.mul_le_mul_right _ hU)
  have he : (shell g L).card ≤ (retained g L n).card + 2 * ⌊R⌋₊ * r.factorial := by
    have hd : T.card + (retained g L n).card = (shell g L).card :=
      card_sdiff_add_card_eq_card (filter_subset _ _)
    omega
  have hR : 0 ≤ R := le_trans (by positivity) h₂
  exact (show ((shell g L).card:ℝ) ≤ ((retained g L n).card:ℝ) +
    2 * (⌊R⌋₊:ℝ) * (r.factorial:ℝ) by exact_mod_cast he).trans
    (by gcongr; exact Nat.floor_le hR)

theorem shell_le (g : Fin r → ℕ) {n : ℕ} (hn : 0 < n) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ((shell g L).card:ℝ) ≤
      ((retained g L n).card:ℝ) + ε * WangSieve.H L := by
  let c := max (1 - Grid.step n/2) (0.7:ℝ)
  have hs : 0 < Grid.step n := by unfold Grid.step; positivity
  have hc : 0 < 1 - c := sub_pos.mpr (max_lt (by linarith) (by norm_num))
  have hf : 0 < (r.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos r
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (abl_eventually_logPower_mul_le_rpow 2 (C := 4 * r.factorial / ε) (by positivity) hc),
    eventually_gt_atTop 1] with L hb hL
  have hL' : 1 < (L:ℝ) := by exact_mod_cast hL
  have hlog := Real.log_pos hL'
  refine (edge_count g L n (R := (L:ℝ)^c)
    (Real.rpow_le_rpow_of_exponent_le hL'.le (le_max_left _ _))
    (Real.rpow_le_rpow_of_exponent_le hL'.le (le_max_right _ _))).trans ?_
  apply add_le_add_right
  rw [WangSieve.H, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  calc
    _ = ε/2 * (L:ℝ)^c * (4 * r.factorial / ε * Real.log L ^ 2) := by
      field_simp
      ring
    _ ≤ ε/2 * (L:ℝ)^c * (L:ℝ)^(1 - c) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = ε * ((1/2:ℝ) * L) := by
      rw [mul_assoc, ← Real.rpow_add (by positivity), add_sub_cancel, Real.rpow_one]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (WangSieve.sing_half L) (by positivity)) he.le

end OC.Tile
end
