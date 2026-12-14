import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuFamily

/-!
SPDX-License-Identifier: Apache-2.0

A fixed finite mesh is chosen before letting the even target tend
to infinity.  The grid contains a, b, h and the sieve level D exactly.
-/
noncomputable section
namespace WuChen

def h : ℝ := 8/10000

namespace Mesh
open Finset
open scoped Classical

def scale (n : ℕ) := 20000*(n+1)
def step (n : ℕ) : ℝ := 1 / (scale n : ℝ)
def top (n i : ℕ) : ℝ := (i:ℝ)*step n
def bot (n i : ℕ) : ℝ := top n i - step n
def wt (n i : ℕ) : ℝ := Real.log (top n i) - Real.log (bot n i)

def cells (n : ℕ) (l u : ℝ) : Finset ℕ :=
  (Icc 1 (scale n)).filter fun i => l < top n i ∧ top n i ≤ u

def Edge (n : ℕ) (z : ℝ) : Prop := ∃ i : ℕ, top n i = z

variable {n i j : ℕ} {l u : ℝ}

theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; omega

theorem step_pos (n : ℕ) : 0 < step n := by
  have := scale_pos n
  unfold step
  positivity

theorem step_le (n : ℕ) : step n ≤ 1/20000 := by
  have he : (20000:ℝ) ≤ scale n := by exact_mod_cast (show 20000 ≤ scale n by unfold scale; omega)
  exact one_div_le_one_div_of_le (by norm_num) he

theorem step_zero : Filter.Tendsto step Filter.atTop (nhds 0) := by
  have h₁ : Filter.Tendsto scale Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (f := fun i : ℕ => i)
      (fun i => by change i ≤ scale i; unfold scale; omega) Filter.tendsto_id
  exact tendsto_one_div_atTop_nhds_zero_nat.comp h₁

theorem top_zero (n : ℕ) : top n 0 = 0 := by simp [top]

theorem top_scale (n : ℕ) : top n (scale n) = 1 := by
  have h : (scale n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (scale_pos n).ne'
  simp [top,step,h]

theorem top_nonneg (n i : ℕ) : 0 ≤ top n i :=
  mul_nonneg (Nat.cast_nonneg _) (step_pos n).le

theorem top_strict (n : ℕ) : StrictMono (top n) :=
  fun _ _ ht => mul_lt_mul_of_pos_right (Nat.cast_lt.mpr ht) (step_pos n)

theorem bot_succ (n i : ℕ) : bot n (i+1) = top n i := by
  unfold bot top
  push_cast
  ring

theorem bot_lt (n i : ℕ) : bot n i < top n i := sub_lt_self _ (step_pos n)

theorem top_gap (hij : i < j) : top n i ≤ bot n j := by
  obtain _|j := j
  · omega
  rw [bot_succ]
  exact (top_strict n).monotone (by omega)

theorem top_gap_iff : top n i ≤ bot n j ↔ i < j :=
  ⟨fun hij => (top_strict n).lt_iff_lt.mp (hij.trans_lt (bot_lt _ _)),top_gap⟩

theorem edge_h (n : ℕ) : Edge n h := by
  refine ⟨16*(n+1),?_⟩
  unfold top step scale h
  push_cast
  field_simp
  ring

theorem edge_b (n : ℕ) : Edge n b := by
  refine ⟨3040*(n+1),?_⟩
  unfold top step scale b
  push_cast
  field_simp
  ring

theorem edge_a (n : ℕ) : Edge n a := by
  refine ⟨4890*(n+1),?_⟩
  unfold top step scale a
  push_cast
  field_simp
  ring

theorem edge_bot (hi : 0 < i) : Edge n (bot n i) := by
  obtain _|i := i
  · omega
  exact ⟨i,(bot_succ n i).symm⟩

theorem mem_cells : i ∈ cells n l u ↔ 1 ≤ i ∧ i ≤ scale n ∧ l < top n i ∧ top n i ≤ u := by
  simp only [cells,mem_filter,mem_Icc,and_assoc]

theorem mem_cells_iff (hl : 0 ≤ l) (hu : u ≤ 1) :
    i ∈ cells n l u ↔ l < top n i ∧ top n i ≤ u := by
  rw [mem_cells]
  refine ⟨fun hi => hi.2.2,fun hi => ⟨?_,?_,hi⟩⟩
  · exact (top_strict n).lt_iff_lt.mp ((top_zero n).trans_lt (hl.trans_lt hi.1))
  exact (top_strict n).le_iff_le.mp ((hi.2.trans hu).trans_eq (top_scale n).symm)

theorem bot_ge (hl : Edge n l) (hi : i ∈ cells n l u) : l ≤ bot n i := by
  obtain ⟨j,rfl⟩ := hl
  exact top_gap ((top_strict n).lt_iff_lt.mp (mem_cells.mp hi).2.2.1)

theorem wt_pos (hl : 0 < l) (he : Edge n l) (hi : i ∈ cells n l u) : 0 < wt n i :=
  sub_pos.mpr (Real.log_lt_log (hl.trans_le (bot_ge he hi)) (bot_lt n i))

theorem wt_le (hl : 0 < bot n i) : wt n i ≤ step n / bot n i := by
  have htop := hl.trans (bot_lt n i)
  have he := Real.log_le_sub_one_of_pos (div_pos htop hl)
  rw [Real.log_div htop.ne' hl.ne'] at he
  exact he.trans_eq (by rw [div_sub_one hl.ne',show top n i - bot n i = step n by unfold bot;ring])

theorem h_pos : 0 < h := by norm_num [h]
theorem hb : h < b := by norm_num [h,b]
theorem ba : b < a := by norm_num [b,a]
theorem a_one : a < 1 := by norm_num [a]

end Mesh
end WuChen
end
