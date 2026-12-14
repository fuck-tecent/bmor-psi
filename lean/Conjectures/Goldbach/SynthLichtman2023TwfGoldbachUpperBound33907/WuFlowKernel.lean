import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuFlowKernelBase
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuFlowLayers

/-!
SPDX-License-Identifier: Apache-2.0

The cumulative distribution on the live tree is bounded by the alternating
integral kernels. The final restricted step starts at the raised cutoff.
-/

noncomputable section
namespace WuChen.Flow

open WuChen.Tree Mesh Finset
open scoped Classical

variable {n r j k : ℕ} {u d : ℝ}

private theorem unit_regular (c : ℝ) : Tail.Regular c (fun _ => 1) :=
  ⟨continuousOn_const, fun _ _ => zero_le_one⟩

private theorem unit_mono (c : ℝ) : MonotoneOn (fun _ : ℝ => (1 : ℝ)) (Set.Ici c) :=
  fun _ _ _ _ _ => le_rfl

private theorem initial_bound {c : ℝ} (hr : r ≤ 1) (hu : 2 ≤ u)
    (hc : 0 < c) (hcD : 2 * c ≤ D) :
    initialMass n r u c ≤ (1 + err n) * Tail.rung D c b r (u + err n) := by
  have hD : 0 < D := by norm_num [D]
  have hw := (le_div_iff₀ hc).mpr hcD
  have hs : initial n u c ⊆ Tree.next n [] :=
    fun _ hi => (mem_live.mp (mem_filter.mp hi).1).1
  have hl (i : ℕ) (hi : i ∈ initial n u c) : D/c ≤ left n [] / top n i := by
    rw [left_nil]
    exact div_le_div_of_nonneg_left hD.le (h_pos.trans (mem_cells.mp (hs hi)).2.2.1)
      (mem_filter.mp hi).2.1
  have h := cells_integral (root n) hr hw (le_max_left _ (Tail.upper D b (u + err n)))
    (unit_regular _) (unit_mono _) hs hl (fun _ hi => initial_upper hu hi)
  have hm : mult n r [] = 1 := by
    simp [mult, left_nil, hD.ne']
  rw [Tail.rung_integral hc (h_pos.trans hb) hcD (Nat.cast_nonneg r)
    (hu.trans (le_add_of_nonneg_right (err_pos n).le))]
  simpa only [initialMass, List.nil_append, mul_one, hm] using h

private theorem dist_initial (hr : r ≤ 1) (hu : 2 ≤ u) :
    dist n r 1 allPaths u ≤ major n 2 (Tail.kernel r (Tail.profile r) 2) u := by
  have ha := h_pos.trans (hb.trans ba)
  have hb' := h_pos.trans hb
  have haD : 2 * a ≤ D := by norm_num [a,D]
  have hbD : 2 * b ≤ D := by norm_num [b,D]
  have h₁ := initial_bound (n := n) hr hu ha haD
  have h₂ := initial_bound (n := n) hr hu hb' hbD
  rw [dist_one, Tail.kernel_two, major, Nat.cast_ofNat]
  refine le_trans ?_ (Tail.seed_transfer ha hb' haD hbD (Nat.cast_nonneg r) hu (err_pos n).le)
  rw [Tail.seed, ← mul_div_assoc, mul_add]
  exact div_le_div_of_nonneg_right (add_le_add h₁ h₂) (by norm_num)

private theorem advance {f : ℝ → ℝ} {q : List ℕ → Prop}
    (hj : 1 ≤ j) (hr : r ≤ 1) (hd : 2 ≤ d) (hv : d ≤ u + 1 + err n)
    (hf : Tail.Regular d f)
    (hbound : ∀ v, d ≤ v → dist n r j allPaths v ≤ f v)
    (hl : ∀ xs : List ℕ, xs.length = j → Active n xs → ∀ i ∈ selected n q u xs,
      d ≤ left n xs / top n i) :
    dist n r (j+1) q u ≤
      (1 + err n) * (∫ w in d..(u + 1 + err n), f w / (w - 1 + r)) := by
  have hs : ∀ xs : List ℕ, xs.length = j → Active n xs → selected n q u xs ⊆ Tree.next n xs :=
    fun _ _ _ _ hi => (mem_live.mp (mem_filter.mp hi).1).1
  have hu : ∀ xs : List ℕ, xs.length = j → Active n xs → ∀ i ∈ selected n q u xs,
      left n xs / bot n i ≤ u + 1 + err n := by
    intro xs hlen s i hi
    have hx : xs ≠ [] := by
      intro he
      rw [he, List.length_nil] at hlen
      omega
    exact child_ratio_upper hx (hs xs hlen s hi) (mem_filter.mp hi).2.2
  have h := layers_integral hj hr hd hv (unit_regular _) (unit_mono _) hf hbound hs
    (fun _ _ _ _ _ => trivial) hl hu
  rw [dist_succ n r hj]
  simpa only [mul_one] using h

theorem dist_kernel (hr : r ≤ 1) (hj : 1 ≤ j) (hu : 2 + (↑((j+1) % 2) : ℝ) ≤ u) :
    dist n r j allPaths u ≤ major n (j+1) (Tail.kernel r (Tail.profile r) (j+1)) u := by
  induction j, hj using Nat.le_induction generalizing u with
  | base => exact dist_initial hr (by norm_num at hu; exact hu)
  | succ j hj ih =>
    let d : ℝ := 2 + (↑((j+1) % 2) : ℝ)
    have hd : 2 ≤ d := le_add_of_nonneg_right (Nat.cast_nonneg _)
    have hv : d ≤ u + 1 + err n := by
      have ht : (↑((j+1) % 2) : ℝ) ≤ 1 := by exact_mod_cast (by omega : (j+1) % 2 ≤ 1)
      have hu' : (2 : ℝ) ≤ u := (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hu
      unfold d
      linarith only [ht, hu', err_pos n]
    have hf := Tail.kernel_regular (Nat.cast_nonneg (α := ℝ) r) (Tail.profile_regular r) (j+1)
    refine (advance (q := allPaths) hj hr hd hv (kernel_major_regular hf n (j+1))
      (fun v hv' => ih hv') ?_).trans ?_
    · intro xs hlen s i hi
      exact parent_ratio_lower hj hlen s (mem_live.mp (mem_filter.mp hi).1).1
    · simpa only [major, Nat.cast_add, Nat.cast_one] using
        Tail.kernel_transfer (show 2 ≤ j+1 by omega) hv (err_pos n).le
          (Nat.cast_nonneg (α := ℝ) r) (Tail.profile_regular r)

theorem dist_front (hr : r ≤ 1) (hu : 3 ≤ u) :
    dist n r (2*k+4) allPaths u ≤ major n (2*k+5) (Tail.frontLayer r k) u := by
  refine dist_kernel hr (by omega : 1 ≤ 2*k+4) ?_
  rw [show (2*k+4+1) % 2 = 1 by omega, Nat.cast_one]
  exact (show (2 : ℝ) + 1 = 3 by norm_num).trans_le hu

theorem dist_back (hr : r ≤ 1) (hu : Tail.point 200 2 13 ≤ u) :
    dist n r (2*k+5) (backed n) u ≤ major n (2*k+6) (Tail.backLayer r k) u := by
  have hd := Tail.point_le 200 3 13
  have ha : 2 ≤ Tail.point 200 3 13 := by linarith only [hd]
  have hv : Tail.point 200 3 13 ≤ u + 1 + err n := by
    rw [Tail.point_adjacent]
    linarith only [hu, err_pos n]
  have hf := (Tail.frontLayer_regular r k).restrict hd
  refine (advance (q := backed n) (by omega : 1 ≤ 2*k+4) hr ha hv
    (kernel_major_regular hf n (2*k+5)) (fun v hv' => dist_front hr (hd.trans hv')) ?_).trans ?_
  · intro xs _ _ i hi
    have hq : backed n (xs ++ [i]) := (mem_filter.mp hi).2.1
    exact (show Tail.point 200 3 13 = 3065/1000 by norm_num [Tail.point]).trans_le (hq xs i rfl)
  · have ht := Tail.step_transfer (2*k+5) ha hv (err_pos n).le (Nat.cast_nonneg (α := ℝ) r) hf
    rw [show 2*k+6 = (2*k+5)+1 by rfl]
    simpa only [major, Tail.backLayer, Nat.cast_add, Nat.cast_one] using ht

end WuChen.Flow

end
