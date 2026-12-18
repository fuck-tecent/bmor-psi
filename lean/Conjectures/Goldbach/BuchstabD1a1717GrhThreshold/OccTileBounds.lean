import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.OccTileFine
import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.OccTileRow

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, PortWangRefinedOccupationAsymptoticUpperPremise/TileBounds.lean.
The last cut has moved to one third.
-/

/-! A tile meeting the retained set stays in a narrow product window.
For a tile outside the central range only two end windows are needed. -/

open Finset Filter
open scoped Classical
noncomputable section
namespace OC.Tile

variable {r k L n : ℕ} {b : EXBrick.Brick r} {g : Fin r → ℕ}

private theorem point_band {q : Fin r → ℕ} (hq : q ∈ b.points L) :
    (val b.lo : ℝ) ≤ val q ∧ (val q : ℝ) ≤ val b.hi := by
  have hs (j : Fin r) : b.lo j < q j ∧ q j ≤ b.hi j :=
    mem_Ioc.mp (mem_filter.mp (Fintype.mem_piFinset.mp hq j)).1
  exact ⟨Nat.cast_le.mpr (prod_le_prod fun j _ => (hs j).1.le),
    Nat.cast_le.mpr (prod_le_prod fun j _ => (hs j).2)⟩

private theorem val_ratio {H : ℕ} (hr : r ≤ 11) (hf : Fine b H) :
    (val b.hi : ℝ) ≤ 1.00003 * (val b.lo : ℝ) := by
  unfold val
  rw [Nat.cast_prod, Nat.cast_prod]
  calc
    _ ≤ ∏ j, (1.000002 * (b.lo j:ℝ)) :=
      prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun j _ => hf.ratio j)
    _ = 1.000002^r * ∏ j, (b.lo j:ℝ) := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 1.000002) hr).trans (by norm_num)

private theorem valid_of_fine (s : BB.Blocks.Site k L) (hr : r ≤ 11) (hf : Fine b (2^k))
    (hup : (val b.lo : ℝ) ≤ L) : b.Valid (2^k) := by
  refine ⟨hf.ge, hf.ord, fun j => ?_, hf.le, ?_⟩
  · have h : (b.hi j:ℝ) ≤ 2 * (b.lo j:ℝ) := by
      linarith only [hf.ratio j, Nat.cast_nonneg (α := ℝ) (b.lo j)]
    exact_mod_cast h
  · have hh : (L:ℝ) ≤ ((2^k:ℕ):ℝ) := Nat.cast_le.mpr s.high
    have h : (val b.hi:ℝ) ≤ 2 * ((2^k:ℕ):ℝ) := by
      linarith only [val_ratio hr hf, hup, hh, Nat.cast_nonneg (α := ℝ) L]
    exact_mod_cast h

private theorem bounds_aux (s : BB.Blocks.Site k L) (hr : r ≤ 11) (hf : Fine b (2^k))
    (hbig : 1.00003 ≤ (L:ℝ)^(Grid.step n/2))
    (hp : b.points L ⊆ pool g L) {p : Fin r → ℕ}
    (hp₀ : p ∈ retained g L n) (hp₁ : p ∈ b.points L) :
    b.Valid (2^k) ∧ b.points L ⊆ window g L 0 1.0001 n ∧
      (¬ b.Central (2^k) L → b.points L ⊆ outer g L n) := by
  obtain ⟨hsh,hl,_⟩ := mem_filter.mp hp₀
  have hu : (val p:ℝ) ≤ L := Nat.cast_le.mpr (mem_filter.mp hsh).2.1.le
  obtain ⟨hpl,hpu⟩ := point_band hp₁
  have hratio := val_ratio hr hf
  have hL : (0:ℝ) < L := by exact_mod_cast s.pos
  have hlo : (L:ℝ)^(1 - Grid.step n) ≤ val b.lo := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 1.00003 by norm_num)
    calc
      _ ≤ (L:ℝ)^(Grid.step n/2) * (L:ℝ)^(1 - Grid.step n) :=
        mul_le_mul_of_nonneg_right hbig (by positivity)
      _ = (L:ℝ)^(1 - Grid.step n/2) := by
        rw [← Real.rpow_add hL]
        congr 1
        ring
      _ ≤ _ := hl.trans (hpu.trans hratio)
  have hhi : (val b.hi : ℝ) ≤ 1.0001 * L := by
    linarith only [hratio, hpl, hu, hL]
  have hw : b.points L ⊆ window g L 0 1.0001 n := by
    intro q hq
    obtain ⟨hql,hqu⟩ := point_band hq
    exact mem_filter.mpr ⟨hp hq, hlo.trans hql, by simp, hqu.trans hhi⟩
  refine ⟨valid_of_fine s hr hf (hpl.trans hu), hw, ?_⟩
  intro hnot q hq
  obtain ⟨hq₁,hq₂,hq₃,hq₄⟩ := mem_filter.mp (hw hq)
  obtain ⟨hql,hqu⟩ := point_band hq
  by_cases hbot : 2^k ≤ 400000 * val b.lo
  · have htop : 999*L < 1000 * val b.hi := lt_of_not_ge fun h => hnot ⟨hbot,h⟩
    have htop' : 999 * (L:ℝ) < 1000 * (val b.hi:ℝ) := by exact_mod_cast htop
    refine mem_union.mpr (Or.inr (mem_filter.mpr ⟨hq₁,hq₂,?_,hq₄⟩))
    linarith only [htop',hratio,hql,hL]
  · have hbot' : 400000 * (val b.lo:ℝ) < 2 * (L:ℝ) := by
      exact_mod_cast (lt_of_not_ge hbot).trans_le s.low
    refine mem_union.mpr (Or.inl (mem_filter.mpr ⟨hq₁,hq₂,hq₃,?_⟩))
    linarith only [hbot',hratio,hqu,hL]

theorem tile_bounds {n : ℕ} (hn : 0 < n) :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, BB.Blocks.Site k L →
      ∀ {r : ℕ}, r ≤ 11 → ∀ {g : Fin r → ℕ}, (∀ j, g j ≤ 4) → ∀ t ∈ good g k L n,
        let b := tile g L t
        b.Valid (2^k) ∧ b.points L ⊆ window g L 0 1.0001 n ∧
          (¬ b.Central (2^k) L → b.points L ⊆ outer g L n) := by
  have hpos : 0 < Grid.step n/2 := by unfold Grid.step; positivity
  have ht := ((tendsto_rpow_atTop hpos).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    1.00003
  filter_upwards [tile_fine, WangSieve.eventually_on_block ht] with
    k hk hb L s r hr g hg t ht
  obtain ⟨_, p, hp, hp'⟩ := mem_filter.mp ht
  have hf := hk L s hg (t := t) ⟨p,hp'⟩
  exact bounds_aux s hr hf (hb L s.low) (fun _ hq => (mem_tile.mp hq).1) hp hp'

end OC.Tile
end
