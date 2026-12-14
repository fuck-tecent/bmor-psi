import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuFlow
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuTailLayers

/-!
SPDX-License-Identifier: Apache-2.0

The initial split has two half-weights. At subsequent levels the even
parent gives the threshold three, and the odd parent gives two.
-/
noncomputable section
namespace WuChen.Flow

open WuChen.Tree Mesh Finset
open scoped Classical

variable {n r j i : ℕ} {d u : ℝ} {xs : List ℕ}

theorem cap_step (hi : i ∈ Tree.next n xs) :
    top n i ≤ bot n i + min b (bot n i) * err n := by
  have hh := le_min hb.le (bot_ge (edge_h n) hi)
  have he := mul_le_mul_of_nonneg_right hh (err_pos n).le
  have hstep : h * err n = Mesh.step n := by
    rw [err, mul_div_cancel₀ _ h_pos.ne']
  rw [hstep] at he
  exact (show top n i = bot n i + Mesh.step n by rw [bot, sub_add_cancel]).trans_le
    (add_le_add_right he _)

theorem child_ratio_upper (hx : xs ≠ []) (hi : i ∈ Tree.next n xs)
    (hu : left n (xs ++ [i]) / cut n (xs ++ [i]) ≤ u) :
    left n xs / bot n i ≤ u + 1 + err n := by
  rw [left_snoc, on_snoc hi hx] at hu
  have hb' := h_pos.trans_le (bot_ge (edge_h n) hi)
  have ht := (cap_step hi).trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (err_pos n).le) _)
  rw [div_le_iff₀ hb'] at hu ⊢
  linarith only [hu,ht]

theorem parent_ratio_lower (hj : 1 ≤ j) (hlen : xs.length = j)
    (s : Active n xs) (hi : i ∈ Tree.next n xs) :
    2 + (↑((j+1) % 2) : ℝ) ≤ left n xs / top n i := by
  have hx : xs ≠ [] := by
    intro he
    rw [he,List.length_nil] at hlen
    omega
  have ht := h_pos.trans (mem_cells.mp hi).2.2.1
  apply (le_div_iff₀ ht).mpr
  rcases Nat.even_or_odd j with he | ho
  · have hmod := Nat.even_iff.mp he
    rw [show (j+1) % 2 = 1 by omega, Nat.cast_one, show (2 : ℝ) + 1 = 3 by norm_num]
    exact cube hi hx (by rw [hlen]; exact he)
  · have hmod := Nat.odd_iff.mp ho
    rw [show (j+1) % 2 = 0 by omega, Nat.cast_zero, add_zero]
    exact (mul_le_mul_of_nonneg_left (top_le_cut hi hx) (by norm_num : (0 : ℝ) ≤ 2)).trans
      (s.negative (by rw [hlen]; exact ho))

def initial (n : ℕ) (u c : ℝ) : Finset ℕ :=
  (live n []).filter fun i => top n i ≤ c ∧ left n [i] / cut n [i] ≤ u

def initialMass (n r : ℕ) (u c : ℝ) : ℝ :=
  ∑ i ∈ initial n u c, wt n i * mult n r [i]

theorem dist_one (n r : ℕ) (u : ℝ) :
    dist n r 1 allPaths u = (initialMass n r u a + initialMass n r u b) / 2 := by
  simp only [dist, layer, initialMass, initial, sum_filter, ← sum_add_distrib, sum_div]
  refine sum_congr rfl fun i hi => ?_
  have ha := (mem_cells.mp (live_sub n [] hi)).2.2.2
  by_cases hb' : top n i ≤ b <;> by_cases hu : left n [i] / cut n [i] ≤ u <;>
    simp [slice, allPaths, rate, Pack.Grid.firstWeight, ha, hb', hu]
  ring

theorem initial_upper {c : ℝ} (hu : 2 ≤ u) (hi : i ∈ initial n u c) :
    left n [] / bot n i ≤ max (D / c) (Tail.upper D b (u + err n)) := by
  obtain ⟨hl, _, ht⟩ := mem_filter.mp hi
  have hn := (mem_live.mp hl).1
  rw [left_nil]
  refine le_trans ?_ (le_max_right _ _)
  apply Tail.upper_cap_transfer (by norm_num [D]) hu (err_pos n).le
    (h_pos.trans_le (bot_ge (edge_h n) hn)) (h_pos.trans hb) (cap_step hn)
  simpa only [left, cut, Pack.mass_cons, Pack.mass_nil, add_zero, List.getLast?_singleton,
    Option.map_some, Option.getD_some] using ht

def selected (n : ℕ) (q : List ℕ → Prop) (u : ℝ) (xs : List ℕ) : Finset ℕ :=
  (live n xs).filter fun i => q (xs ++ [i]) ∧ left n (xs ++ [i]) / cut n (xs ++ [i]) ≤ u

theorem dist_succ (n r : ℕ) (hj : 1 ≤ j) (q : List ℕ → Prop) (u : ℝ) :
    dist n r (j+1) q u =
      layer n (wt n) j fun xs => ∑ i ∈ selected n q u xs, wt n i * mult n r (xs ++ [i]) := by
  rw [dist, layer]
  refine layer_congr fun xs hlen _ => ?_
  have hx : xs ≠ [] := by
    intro he
    rw [he, List.length_nil] at hlen
    omega
  rw [selected, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  simp [slice, rate, hx, mul_ite]

theorem kernel_major_regular {f : ℝ → ℝ} (hf : Tail.Regular d f) (n j : ℕ) :
    Tail.Regular d (major n j f) := by
  have he := err_pos n
  exact Tail.shift_regular hf (by positivity : 0 ≤ (j : ℝ) * err n)
    (by positivity : 0 ≤ (1 + err n) ^ (j ^ 2))

end WuChen.Flow

end
