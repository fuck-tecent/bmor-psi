import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.OccVolumeBasic
import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.OccMesh

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, PortWangRefinedOccupationAsymptoticUpperPremise/VolumeCell.lean.
The last cut has moved to one third.
-/

/-! Unique cell of a point and a common integrable bound for all mesh sums. -/

open Finset MeasureTheory Filter
open scoped Classical Topology

noncomputable section
namespace OC.Grid

variable {d : ℕ} {t : Fin d → ℝ} {n : ℕ} {i : Fin d → ℕ}

def InCube (t : Fin d → ℝ) : Prop := ∀ j, 0 ≤ t j ∧ t j < 1

def boxIndex (n : ℕ) (t : Fin d → ℝ) (j : Fin d) : ℕ := ⌊t j * n⌋₊

theorem boxIndex_mem (hn : 0 < n) (ht : InCube t) : boxIndex n t ∈ cells d n := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  apply Fintype.mem_piFinset.mpr
  intro j
  apply mem_range.mpr
  rw [boxIndex, Nat.floor_lt (mul_nonneg (ht j).1 hp.le)]
  simpa using (mul_lt_mul_of_pos_right (ht j).2 hp)

theorem mem_boxIndex_rect (hn : 0 < n) (ht : InCube t) : t ∈ rect n (boxIndex n t) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  apply Set.mem_univ_pi.mpr
  intro j
  exact ⟨(div_le_iff₀ hp).mpr (Nat.floor_le (mul_nonneg (ht j).1 hp.le)),
    (lt_div_iff₀ hp).mpr (Nat.lt_floor_add_one _)⟩

private theorem index_of_mem (hn : 0 < n) (ht : t ∈ rect n i) : boxIndex n t = i := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  funext j
  have hj : left n i j ≤ t j ∧ t j < right n i j := Set.mem_univ_pi.mp ht j
  have hlo : (i j:ℝ) ≤ t j * (n:ℝ) := (div_le_iff₀ hp).mp hj.1
  exact (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans hlo)).mpr
    ⟨hlo, (lt_div_iff₀ hp).mp hj.2⟩

private theorem cube_of_mem (hn : 0 < n) (hi : i ∈ cells d n) (ht : t ∈ rect n i) :
    InCube t := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  intro j
  have hj : left n i j ≤ t j ∧ t j < right n i j := Set.mem_univ_pi.mp ht j
  have hij : i j + 1 ≤ n := mem_range.mp (Fintype.mem_piFinset.mp hi j)
  refine ⟨le_trans (by unfold left; positivity) hj.1, hj.2.trans_le ?_⟩
  rw [right, div_le_iff₀ hp, one_mul]
  exact_mod_cast hij

theorem approx_eval (g : Fin (d+1) → ℕ) (hn : 0 < n) (t : Fin d → ℝ) :
    approx g n t =
      if InCube t ∧ keep g n (boxIndex n t) then value n (boxIndex n t) else 0 := by
  unfold approx
  split_ifs with h
  · have ha : boxIndex n t ∈ active g n := mem_filter.mpr ⟨boxIndex_mem hn h.1, h.2⟩
    rw [sum_eq_single_of_mem (boxIndex n t) ha]
    · exact Set.indicator_of_mem (mem_boxIndex_rect hn h.1) _
    · intro i _ hne
      exact Set.indicator_of_notMem (fun hti => hne (index_of_mem hn hti).symm) _
  · apply sum_eq_zero
    intro i hi
    obtain ⟨hc,hk⟩ := mem_filter.mp hi
    refine Set.indicator_of_notMem (fun hti => h ⟨cube_of_mem hn hc hti, ?_⟩) _
    rwa [index_of_mem hn hti]

def envelope (d : ℕ) : (Fin d → ℝ) → ℝ :=
  (Set.Icc (fun _ => (0:ℝ)) (fun _ => 1)).indicator (fun _ => (13:ℝ)^(d+1))

theorem integrable_envelope (d : ℕ) : Integrable (envelope d) :=
  (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc

theorem approx_bound (g : Fin (d+1) → ℕ) (hn : 0 < n) (t : Fin d → ℝ) :
    ‖approx g n t‖ ≤ envelope d t := by
  rw [approx_eval g hn, envelope]
  split_ifs with h
  · have ht : t ∈ Set.Icc (fun _ => (0:ℝ)) (fun _ => 1) :=
      ⟨fun j => (h.1 j).1, fun j => (h.1 j).2.le⟩
    rw [Set.indicator_of_mem ht]
    exact weight_bound (fun j => (h.2.1 j).1) h.2.2.1
  · rw [norm_zero]
    exact Set.indicator_nonneg (fun _ _ => by positivity) _

end OC.Grid
end
