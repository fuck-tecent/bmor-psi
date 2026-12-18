import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.OccTile
import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.OccVolumeBasic

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, PortWangRefinedOccupationAsymptoticUpperPremise/TileRow.lean.
The last cut has moved to one third.
-/

/-! The rows of a fine tile are contiguous among the primes coprime to the level. -/

open Finset
namespace OC.Tile

theorem index_mono : Monotone index := by
  have hm (n : ℕ) : Monotone (fun p : ℕ => Nat.log 2 (p ^ n)) :=
    fun _ _ hp => Nat.log_mono_right (Nat.pow_le_pow_left hp n)
  exact hm 1000000

theorem mem_segment_row {j L t p : ℕ} :
    p ∈ EXBrick.segment L (bottom (row j L t)) (top (row j L t)) ↔ p ∈ row j L t := by
  by_cases hs : (row j L t).Nonempty
  · rw [bottom,top,dite_eq_left hs,dite_eq_left hs]
    constructor
    · intro hp
      obtain ⟨hm,hpr,hcp⟩ := mem_filter.mp hp
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hm
      have hmin : (row j L t).min' hs ≤ p := by omega
      obtain ⟨h₁,e₁⟩ := mem_filter.mp ((row j L t).min'_mem hs)
      obtain ⟨h₂,e₂⟩ := mem_filter.mp ((row j L t).max'_mem hs)
      have h₃ := (mem_filter.mp h₁).2.2.2.1
      obtain ⟨hr,_,_,_,h₄⟩ := mem_filter.mp h₂
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_lt hu
        (mem_range.mp hr)),hpr,hpr.coprime_iff_not_dvd.mp hcp.symm,
        h₃.trans (Nat.cast_le.mpr hmin),lt_of_le_of_lt (Nat.cast_le.mpr hu) h₄⟩,?_⟩
      exact le_antisymm ((index_mono hu).trans_eq e₂) (e₁.symm.trans_le (index_mono hmin))
    · intro hp
      have h₁ := (row j L t).min'_le _ hp
      obtain ⟨_,hpr,hnd,_,_⟩ := mem_filter.mp (mem_filter.mp hp).1
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,(row j L t).le_max' _ hp⟩,
        hpr,(hpr.coprime_iff_not_dvd.mpr hnd).symm⟩
      have := hpr.pos
      omega
  · rw [not_nonempty_iff_eq_empty.mp hs]
    simp [bottom,top,EXBrick.segment]
    omega

theorem mem_tile {r : ℕ} {g : Fin r → ℕ} {L : ℕ} {t q : Fin r → ℕ} :
    q ∈ (tile g L t).points L ↔ q ∈ pool g L ∧ (fun j => index (q j)) = t := by
  simp only [EXBrick.Brick.points,EXBrick.Brick.side,tile,Fintype.mem_piFinset,mem_segment_row,pool]
  simp only [row,mem_filter,forall_and,funext_iff]

private theorem log_power_bound {p k : ℕ} (hp : p ≤ 2 ^ k) (n : ℕ) :
    Nat.log 2 (p ^ n) ≤ k * n := by
  apply (Nat.log_mono_right (Nat.pow_le_pow_left hp n)).trans_eq
  rw [← pow_mul,Nat.log_pow (by decide : 1 < 2)]

theorem cover {r k L : ℕ} {g : Fin r → ℕ} (hg : ∀ j, g j ≤ 4)
    (s : BB.Blocks.Site k L) {q : Fin r → ℕ} (hq : q ∈ pool g L) :
    (fun j => index (q j)) ∈ indices r k := by
  refine Fintype.mem_piFinset.mpr fun j => mem_range.mpr (Nat.lt_succ_of_le ?_)
  have hu := (mem_filter.mp (Fintype.mem_piFinset.mp hq j)).2.2.2.2
  have hL : (1:ℝ) ≤ L := Nat.one_le_cast.mpr ((by decide : 1 ≤ 8).trans s.big)
  have hlt := hu.trans_le (Real.rpow_le_rpow_of_exponent_le hL (edge_bounds (hg j)).2.2)
  rw [Real.rpow_one] at hlt
  exact log_power_bound ((Nat.cast_le.mp hlt.le).trans s.high) _

end OC.Tile
