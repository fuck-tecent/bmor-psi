import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuFlow
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuTailLayers

/-!
SPDX-License-Identifier: Apache-2.0

The long odd layers allow only the low correction. Assign the ratio
at its upper tag endpoint to a half-open interval of length 1/200.
The intercept is integrated with reciprocal remaining level, the slope
with constant weight. Original proof by Tazocin with Codex assistance.
-/

noncomputable section
namespace WuChen.Flow
open WuChen.Tree Mesh Pack Finset
open scoped Classical

private theorem price_interval {u : ℝ} (hu : Tail.point 200 2 13 ≤ u) (j : ℕ)
    (hj : u < Tail.point 200 2 j) :
    ∃ i ∈ Ico 13 j, Tail.point 200 2 i ≤ u ∧ u < Tail.point 200 2 (i + 1) := by
  induction j with
  | zero => exact (hj.not_ge ((Tail.point_mono 200 2 (Nat.zero_le 13)).trans hu)).elim
  | succ j ih =>
    by_cases hlt : u < Tail.point 200 2 j
    · obtain ⟨i,hi,h⟩ := ih hlt
      exact ⟨i,mem_Ico.mpr ⟨(mem_Ico.mp hi).1, (mem_Ico.mp hi).2.trans (Nat.lt_succ_self j)⟩,h⟩
    have h13 : 13 ≤ j := by
      by_contra! hj'
      exact hj.not_ge ((Tail.point_mono 200 2 (show j + 1 ≤ 13 by omega)).trans hu)
    exact ⟨j,mem_Ico.mpr ⟨h13,Nat.lt_succ_self j⟩,le_of_not_gt hlt,hj⟩

def inPayBand (n i : ℕ) (xs : List ℕ) (t : ℕ) : Prop :=
  backed n xs ∧ Tail.point 200 2 i ≤ left n xs / top n t ∧
    left n xs / top n t < Tail.point 200 2 (i+1)

def payTags (i n : ℕ) (xs : List ℕ) : Finset ℕ :=
  (Tree.next n xs).filter (inPayBand n i xs)

def payPiece (n : ℕ) (xs : List ℕ) (t : ℕ) (g c : ℝ) : ℝ :=
  4 / D * (wt n t * (mult n 0 (xs ++ [t]) * (g + 1/400))) +
  4 * (wt n t * (mult n 1 (xs ++ [t]) * c))

def payRow (n i : ℕ) (xs : List ℕ) (g c : ℝ) : ℝ :=
  ∑ t ∈ payTags i n xs, payPiece n xs t g c

def payLevel (n r j i : ℕ) (b : ℝ) : ℝ :=
  layer n (wt n) j fun xs =>
    ∑ t ∈ payTags i n xs, wt n t * (mult n r (xs ++ [t]) * b)

variable {n i j k t : ℕ} {xs : List ℕ} {g c : ℝ}

theorem payLevel_eq (n j i : ℕ) (g c : ℝ) :
    (layer n (wt n) j fun xs => payRow n i xs g c) =
      4/D * payLevel n 0 j i (g + 1/400) + 4 * payLevel n 1 j i c := by
  simp only [payRow, payPiece, sum_add_distrib, ← mul_sum, layer_add, layer_mul, payLevel]

private theorem payPiece_nn (s : Active n xs) (ht : t ∈ Tree.next n xs)
    (p : Tail.Price (Tail.point 200 2 i) g c) : 0 ≤ payPiece n xs t g c := by
  have hw := wt_nn n t (next_sub n xs ht)
  have hr := (s.next ht).drop_pos
  have hD : 0 < D := by norm_num [D]
  have hg := p.intercept
  have hc := p.slope
  simp [payPiece, mult]
  positivity

private theorem payPiece_bound (s : Active n xs) (ht : t ∈ Tree.next n xs)
    (hx : xs ≠ []) (hl : PayLow (top n) xs t) (hb : inPayBand n i xs t)
    (p : Tail.Price (Tail.point 200 2 i) g c) :
    wt n t * rate n xs t * fee n xs t ≤ payPiece n xs t g c := by
  have hq : Charge (top n) xs t := Or.inr hl
  have hf := s.frame_snoc ht
  have hr := (s.next ht).drop_pos
  have ht' : 0 < top n t := hf.last_pos
  have hu := (le_div_iff₀ ht').mp hb.2.1
  have hR : (Tail.point 200 2 i - 1) * top n t ≤ left n (xs ++ [t]) := by
    rw [left_snoc, sub_mul, one_mul]
    linarith only [hu]
  have hcost := p.cost ht' hR (1/400)
  have hD : D ≠ 0 := by norm_num [D]
  rw [rate, ite_eq_right hx, mul_one, fee, ite_eq_right (paid_not_dropped hq),
    ite_eq_left hq, budget, level_low hf hl]
  calc
    _ ≤ wt n t * (4 * (g + 1/400) / left n (xs ++ [t]) + 4*c) := by
      refine mul_le_mul_of_nonneg_left (le_trans ?_ hcost) (wt_nn n t (next_sub n xs ht))
      exact sub_le_sub_left (div_le_div_of_nonneg_right (by norm_num) hr.le) _
    _ = _ := by
      simp [payPiece, mult]
      field_simp

private theorem payTag_bound {G H : ℕ → ℝ}
    (hp : ∀ i, 13 ≤ i → i < 100 → Tail.Price (Tail.point 200 2 i) (G i) (H i))
    (s : Active n xs) (hx : xs.length = 2*k+5) (ht : t ∈ Tree.next n xs) :
    wt n t * rate n xs t * fee n xs t ≤
      ∑ i ∈ Ico 13 100, if inPayBand n i xs t then payPiece n xs t (G i) (H i) else 0 := by
  have hnn : ∀ i ∈ Ico 13 100, 0 ≤
      if inPayBand n i xs t then payPiece n xs t (G i) (H i) else 0 := by
    intro i hi
    split
    · exact payPiece_nn s ht (hp i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2)
    exact le_rfl
  by_cases hq : Charge (top n) xs t
  · have hl : PayLow (top n) xs t := by
      rcases hq with ⟨_,_,_,_,rfl,_⟩|hl
      · simp only [List.length_cons, List.length_nil] at hx
        omega
      exact hl
    have hf := s.frame_snoc ht
    have hb : backed n xs := by
      rintro ys i rfl
      exact (hl.prev_bound hf s.clear).1
    have hu : Tail.point 200 2 13 ≤ left n xs / top n t := by
      rw [show Tail.point 200 2 13 = 2065/1000 by norm_num [Tail.point]]
      exact (hl.ratio_bounds hf s.clear).1
    have hv : left n xs / top n t < Tail.point 200 2 100 := by
      rw [show Tail.point 200 2 100 = 5/2 by norm_num [Tail.point]]
      exact (hl.ratio_bounds hf s.clear).2
    obtain ⟨i,hi,huv⟩ := price_interval hu 100 hv
    have hi' : inPayBand n i xs t := ⟨hb,huv⟩
    refine le_trans ?_ (single_le_sum hnn hi)
    rw [ite_eq_left hi']
    have hne : xs ≠ [] := by intro he; rw [he, List.length_nil] at hx; omega
    exact payPiece_bound s ht hne hl hi' (hp i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2)
  have hd : ¬ Drop (top n) D xs t := by
    intro hd
    have he := Nat.even_iff.mp hd.even
    omega
  rw [fee, ite_eq_right hd, ite_eq_right hq, mul_zero]
  exact sum_nonneg hnn

theorem debit_pay_le {G H : ℕ → ℝ}
    (hp : ∀ i, 13 ≤ i → i < 100 → Tail.Price (Tail.point 200 2 i) (G i) (H i))
    (n k : ℕ) :
    debit n (2*k+5) ≤ ∑ i ∈ Ico 13 100,
      layer n (wt n) (2*k+5) (fun xs => payRow n i xs (G i) (H i)) := by
  rw [← layer_sum n (wt n) (2*k+5) (Ico 13 100) (fun i xs => payRow n i xs (G i) (H i))]
  apply layer_mono (wt_nn n)
  intro xs hx s
  simp only [payRow, payTags, sum_filter]
  rw [sum_comm (s := Ico 13 100)]
  exact sum_le_sum fun t ht => payTag_bound hp s hx ht

end WuChen.Flow
end
