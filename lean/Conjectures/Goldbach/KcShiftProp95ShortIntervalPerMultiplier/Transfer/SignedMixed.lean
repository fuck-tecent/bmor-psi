import Mathlib
import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Transfer.SignedBox

/-! Proposition 10.17, Step 6 (owner KTt): the cubes on which the new indicators of a path are
not constant.

In the coordinates `(s, t₀, r)` of `ChowlaMT` write `F1 w = s τ(w)` and
`F2 w = t₀ τ(w) - (a / (b s)) w₂` (the two rows of `boxSet a b w`, i.e. `u₁(w)/A` and
`u₂(w)/M₂`).

* `cellSet`: the cell test of one transition, `β₁ ≤ F1 w · F2 w' ≤ β₂`, relaxed outside the two
  boxes.  `mixed_cellSet_le`: its mixed cells are those of the two boxes plus `O(N² W)`.
* `rho2`: the second ratio `-r_rel w r + (a/b) / (F1 w · F2 w)`; `rho2_sub`: the identity
  `ρ₂(r) - ρ₂(r') = (s t₀)² (r' - r) / (G G')`, `G = s F2`.
* `extSet`: the test `E (ρ₂ w)` for a predicate `E` that changes only across `Z + ℤ`, relaxed
  outside the box.  `mixed_extSet_le`: its mixed cells are those of the box plus
  `O(N² #Z W²)`. -/

namespace KcShift95.Signed

open ChowlaMT
open Classical

noncomputable section

/-- The first row `s τ(w)`. -/
def F1 (w : ℤ × ℤ) (q : ℝ × ℝ × ℝ) : ℝ := q.1 * ((w.1 : ℝ) + q.2.2 * (w.2 : ℝ))

/-- The second row `t₀ τ(w) - (a/(b s)) w₂`. -/
def F2 (a b : ℝ) (w : ℤ × ℤ) (q : ℝ × ℝ × ℝ) : ℝ :=
  q.2.1 * ((w.1 : ℝ) + q.2.2 * (w.2 : ℝ)) - (a / (b * q.1)) * (w.2 : ℝ)

lemma mem_boxSet_iff (a b : ℝ) (w : ℤ × ℤ) (q : ℝ × ℝ × ℝ) :
    q ∈ boxSet a b w ↔ 1 ≤ F1 w q ∧ F1 w q ≤ 16 ∧ 1 ≤ F2 a b w q ∧ F2 a b w q ≤ 2 := by
  simp only [boxSet, F1, F2, Set.mem_ofPred_eq]

/-! ## Counting along a line -/

/-- Points of a finite set of indices on which `f` moves by at least `σ` per step and stays
within `δ` of `β`: at most `2δ/σ + 1`. -/
theorem count_sep (S : Finset ℕ) (f : ℕ → ℝ) (σ β δ : ℝ) (hσ : 0 < σ) (hδ : 0 ≤ δ)
    (hf : ∀ i ∈ S, ∀ j ∈ S, i ≤ j → ((j : ℝ) - (i : ℝ)) * σ ≤ |f j - f i|) :
    ((S.filter (fun i => |f i - β| ≤ δ)).card : ℝ) ≤ 2 * δ / σ + 1 := by
  set T := S.filter (fun i => |f i - β| ≤ δ) with hT
  rcases T.eq_empty_or_nonempty with h | h
  · rw [h, Finset.card_empty, Nat.cast_zero]; positivity
  · have hm := T.min'_mem h
    have hM := T.max'_mem h
    have hsub : T ⊆ Finset.Icc (T.min' h) (T.max' h) := by
      intro x hx
      rw [Finset.mem_Icc]
      exact ⟨T.min'_le x hx, T.le_max' x hx⟩
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hcard
    have hle : T.min' h ≤ T.max' h := T.min'_le _ hM
    have hcardR : (T.card : ℝ) ≤ ((T.max' h : ℕ) : ℝ) - ((T.min' h : ℕ) : ℝ) + 1 := by
      have : (T.card : ℝ) ≤ ((T.max' h + 1 - T.min' h : ℕ) : ℝ) := by exact_mod_cast hcard
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at this
      linarith
    have h1 := Finset.mem_filter.mp hm
    have h2 := Finset.mem_filter.mp hM
    have hsep := hf _ h1.1 _ h2.1 hle
    have a1 := abs_le.mp h1.2
    have a2 := abs_le.mp h2.2
    have hd : |f (T.max' h) - f (T.min' h)| ≤ 2 * δ := by
      rw [abs_le]; constructor <;> linarith
    have : ((T.max' h : ℕ) : ℝ) - ((T.min' h : ℕ) : ℝ) ≤ 2 * δ / σ := by
      rw [le_div_iff₀ hσ]; linarith
    linarith

/-! ## The cell test of one transition -/

/-- The cell test `β₁ ≤ F1 w · F2 w' ≤ β₂`, relaxed outside the boxes of `w` and `w'`. -/
def cellSet (a b β₁ β₂ : ℝ) (w w' : ℤ × ℤ) : Set (ℝ × ℝ × ℝ) :=
  {q | q ∈ boxSet a b w → q ∈ boxSet a b w' →
    β₁ ≤ F1 w q * F2 a b w' q ∧ F1 w q * F2 a b w' q ≤ β₂}

/-- The corner value of `F1 w` of the cell `(i₁, ·, i₃)`. -/
def c1 (N : ℕ) (w : ℤ × ℤ) (i₁ i₃ : ℕ) : ℝ :=
  (1 + 15 * (i₁ : ℝ) / N) * ((w.1 : ℝ) + ((i₃ : ℝ) / N) * (w.2 : ℝ))

/-- The corner value of `F2 w` of the cell `(i₁, j, i₃)`. -/
def c2 (N : ℕ) (a b : ℝ) (w : ℤ × ℤ) (i₁ j i₃ : ℕ) : ℝ :=
  (1 + (j : ℝ) / N) * ((w.1 : ℝ) + ((i₃ : ℝ) / N) * (w.2 : ℝ)) -
    (a / (b * (1 + 15 * (i₁ : ℝ) / N))) * (w.2 : ℝ)

/-- Cells whose corner product `c1 w · c2 w'` is within `δ` of `β`. -/
def Ucell (N : ℕ) (a b : ℝ) (w w' : ℤ × ℤ) (δ β : ℝ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range N ×ˢ Finset.range N).filter
      (fun p : ℕ × ℕ => (1 : ℝ) / 2 ≤ c1 N w p.1 p.2 ∧
        (1 : ℝ) / 32 ≤ (w'.1 : ℝ) + ((p.2 : ℝ) / N) * (w'.2 : ℝ))).biUnion
    (fun p => ((Finset.range N).filter (fun j : ℕ =>
        |c1 N w p.1 p.2 * c2 N a b w' p.1 j p.2 - β| ≤ δ)).image
      (fun j => (p.1, j, p.2)))

theorem Ucell_card (N : ℕ) (a b : ℝ) (w w' : ℤ × ℤ) (W β : ℝ) (hW : 0 ≤ W)
    (hN : (0 : ℝ) < N) :
    ((Ucell N a b w w' (874 * W / N) β).card : ℝ) ≤ (N : ℝ) ^ 2 * (111872 * W + 1) := by
  unfold Ucell
  refine G13_card_biUnion ?_ (by positivity) (G13_card_filter_sq N _)
  intro p hp
  obtain ⟨hc1, hl⟩ := (Finset.mem_filter.mp hp).2
  set l0 := (w'.1 : ℝ) + ((p.2 : ℝ) / N) * (w'.2 : ℝ) with hl0
  set k1 := c1 N w p.1 p.2 with hk1
  have hσ : 0 < k1 * l0 / N := div_pos (mul_pos (by linarith) (by linarith)) hN
  refine le_trans (G13_card_image_filter N (fun j : ℕ => k1 * c2 N a b w' p.1 j p.2) _
    (k1 * (l0 - (a / (b * (1 + 15 * (p.1 : ℝ) / N))) * (w'.2 : ℝ)))
    (k1 * l0 / N) β (874 * W / N) hσ (by positivity) (fun j => by
      simp only [c2]; rw [← hl0]; ring)) ?_
  have hkl : (1 : ℝ) / 64 ≤ k1 * l0 := by nlinarith
  have : 2 * (874 * W / N) / (k1 * l0 / N) ≤ 111872 * W := by
    rw [div_le_iff₀ hσ]
    have e1 : 2 * (874 * W / N) = (1748 * W) / N := by ring
    have e2 : 111872 * W * (k1 * l0 / N) = (111872 * W * (k1 * l0)) / N := by ring
    rw [e1, e2]
    apply div_le_div_of_nonneg_right _ hN.le
    nlinarith
  linarith

theorem cell_close (a b : ℝ) (hb : 0 < b) (hab : |a| ≤ b) (w w' : ℤ × ℤ) (W : ℝ)
    (hw1 : |(w.1 : ℝ)| ≤ W) (hw2 : |(w.2 : ℝ)| ≤ W)
    (hw1' : |(w'.1 : ℝ)| ≤ W) (hw2' : |(w'.2 : ℝ)| ≤ W)
    (N : ℕ) (hN : 92 * W + 92 ≤ (N : ℝ)) (i : ℕ × ℕ × ℕ) (hi1 : i.1 < N) (hi2 : i.2.1 < N)
    (hi3 : i.2.2 < N) (q : ℝ × ℝ × ℝ) (hq : q ∈ cellBox N i) (hqw : q ∈ boxSet a b w)
    (hqw' : q ∈ boxSet a b w') :
    |F1 w q * F2 a b w' q - c1 N w i.1 i.2.2 * c2 N a b w' i.1 i.2.1 i.2.2| ≤ 874 * W / N ∧
      (1 : ℝ) / 2 ≤ c1 N w i.1 i.2.2 ∧ (1 : ℝ) / 2 ≤ c2 N a b w' i.1 i.2.1 i.2.2 ∧
      c2 N a b w' i.1 i.2.1 i.2.2 ≤ 3 ∧ c1 N w i.1 i.2.2 ≤ 17 := by
  have hW : 0 ≤ W := le_trans (abs_nonneg _) hw1
  have hNpos : (0 : ℝ) < N := by linarith
  have hδ : 46 * W / N ≤ 1 / 2 := by
    rw [div_le_iff₀ hNpos]; linarith
  have e1 := G13_F1_close w W hw1 hw2 N hNpos i hi1 hi2 hi3 q hq
  have e2 := G13_F2_close' a b hb hab w' W hw1' hw2' N hNpos i hi1 hi2 hi3 q hq
  rw [mem_boxSet_iff] at hqw hqw'
  obtain ⟨p1, p2, -, -⟩ := hqw
  obtain ⟨-, -, p3, p4⟩ := hqw'
  have f1 : |F1 w q - c1 N w i.1 i.2.2| ≤ 46 * W / N := by simpa [F1, c1] using e1
  have f2 : |F2 a b w' q - c2 N a b w' i.1 i.2.1 i.2.2| ≤ 46 * W / N := by
    simpa [F2, c2] using e2
  set A := F1 w q
  set B := F2 a b w' q
  set x := c1 N w i.1 i.2.2
  set y := c2 N a b w' i.1 i.2.1 i.2.2
  have g1 := abs_le.mp f1
  have g2 := abs_le.mp f2
  have hx17 : x ≤ 17 := by linarith
  have hx0 : 1 / 2 ≤ x := by linarith
  refine ⟨?_, hx0, by linarith, by linarith, hx17⟩
  have key : A * B - x * y = (A - x) * B + x * (B - y) := by ring
  rw [key]
  have hB : |B| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  have hx : |x| ≤ 17 := by rw [abs_le]; constructor <;> linarith
  calc |(A - x) * B + x * (B - y)| ≤ |(A - x) * B| + |x * (B - y)| := abs_add_le _ _
    _ = |A - x| * |B| + |x| * |B - y| := by rw [abs_mul, abs_mul]
    _ ≤ 46 * W / N * 2 + 17 * (46 * W / N) := by gcongr
    _ = 874 * W / N := by ring

theorem Ucell_mem (a b : ℝ) (hb : 0 < b) (hab : |a| ≤ b) (w w' : ℤ × ℤ) (W : ℝ)
    (hw1 : |(w.1 : ℝ)| ≤ W) (hw2 : |(w.2 : ℝ)| ≤ W)
    (hw1' : |(w'.1 : ℝ)| ≤ W) (hw2' : |(w'.2 : ℝ)| ≤ W)
    (N : ℕ) (hN : 92 * W + 92 ≤ (N : ℝ)) (i : ℕ × ℕ × ℕ) (hi1 : i.1 < N) (hi2 : i.2.1 < N)
    (hi3 : i.2.2 < N) (q : ℝ × ℝ × ℝ) (hq : q ∈ cellBox N i) (hqw : q ∈ boxSet a b w)
    (hqw' : q ∈ boxSet a b w') (β : ℝ)
    (hβ : |c1 N w i.1 i.2.2 * c2 N a b w' i.1 i.2.1 i.2.2 - β| ≤ 874 * W / N) :
    i ∈ Ucell N a b w w' (874 * W / N) β := by
  have hW : 0 ≤ W := le_trans (abs_nonneg _) hw1
  obtain ⟨-, hc1, -, -, -⟩ := cell_close a b hb hab w w' W hw1 hw2 hw1' hw2' N hN i hi1 hi2
    hi3 q hq hqw hqw'
  have hl0 := G13_l0_ge a b w' W hw2' N (by linarith) i hi1 hi2 hi3 q hq hqw'
  unfold Ucell
  rw [Finset.mem_biUnion]
  refine ⟨(i.1, i.2.2), ?_, ?_⟩
  · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨⟨hi1, hi3⟩, hc1, hl0⟩
  · rw [Finset.mem_image]
    refine ⟨i.2.1, ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨hi2, hβ⟩

theorem mixed_cellSet_sub (a b : ℝ) (hb : 0 < b) (hab : |a| ≤ b) (β₁ β₂ : ℝ)
    (w w' : ℤ × ℤ) (W : ℝ)
    (hw1 : |(w.1 : ℝ)| ≤ W) (hw2 : |(w.2 : ℝ)| ≤ W)
    (hw1' : |(w'.1 : ℝ)| ≤ W) (hw2' : |(w'.2 : ℝ)| ≤ W)
    (N : ℕ) (hN : 92 * W + 92 ≤ (N : ℝ)) :
    mixedCells N (cellSet a b β₁ β₂ w w') ⊆
      (mixedCells N (boxSet a b w) ∪ mixedCells N (boxSet a b w')) ∪
        (Ucell N a b w w' (874 * W / N) β₁ ∪ Ucell N a b w w' (874 * W / N) β₂) := by
  intro i hi
  have hi' := hi
  unfold mixedCells at hi
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_range,
    Finset.mem_range, Finset.mem_range] at hi
  obtain ⟨⟨hi1, hi2, hi3⟩, ⟨q1, hq1c, hq1s⟩, ⟨q2, hq2c, hq2s⟩⟩ := hi
  have hq2s' : ¬ (q2 ∈ boxSet a b w → q2 ∈ boxSet a b w' →
      β₁ ≤ F1 w q2 * F2 a b w' q2 ∧ F1 w q2 * F2 a b w' q2 ≤ β₂) := hq2s
  push Not at hq2s'
  obtain ⟨hb2, hb2', hout⟩ := hq2s'
  have hrange : i ∈ Finset.range N ×ˢ (Finset.range N ×ˢ Finset.range N) := by
    rw [Finset.mem_product, Finset.mem_product, Finset.mem_range, Finset.mem_range,
      Finset.mem_range]
    exact ⟨hi1, hi2, hi3⟩
  by_cases hb1 : q1 ∈ boxSet a b w
  · by_cases hb1' : q1 ∈ boxSet a b w'
    · have hin := hq1s hb1 hb1'
      obtain ⟨cl1, -⟩ := cell_close a b hb hab w w' W hw1 hw2 hw1' hw2' N hN i hi1 hi2 hi3
        q1 hq1c hb1 hb1'
      obtain ⟨cl2, -⟩ := cell_close a b hb hab w w' W hw1 hw2 hw1' hw2' N hN i hi1 hi2 hi3
        q2 hq2c hb2 hb2'
      have a1 := abs_le.mp cl1
      have a2 := abs_le.mp cl2
      apply Finset.mem_union_right
      by_cases hlo : β₁ ≤ F1 w q2 * F2 a b w' q2
      · have hhi := hout hlo
        apply Finset.mem_union_right
        refine Ucell_mem a b hb hab w w' W hw1 hw2 hw1' hw2' N hN i hi1 hi2 hi3 q1 hq1c hb1
          hb1' β₂ ?_
        rw [abs_le]; constructor <;> linarith [hin.2]
      · push Not at hlo
        apply Finset.mem_union_left
        refine Ucell_mem a b hb hab w w' W hw1 hw2 hw1' hw2' N hN i hi1 hi2 hi3 q1 hq1c hb1
          hb1' β₁ ?_
        rw [abs_le]; constructor <;> linarith [hin.1]
    · apply Finset.mem_union_left
      apply Finset.mem_union_right
      unfold mixedCells
      rw [Finset.mem_filter]
      exact ⟨hrange, ⟨q2, hq2c, hb2'⟩, ⟨q1, hq1c, hb1'⟩⟩
  · apply Finset.mem_union_left
    apply Finset.mem_union_left
    unfold mixedCells
    rw [Finset.mem_filter]
    exact ⟨hrange, ⟨q2, hq2c, hb2⟩, ⟨q1, hq1c, hb1⟩⟩

theorem mixed_cellSet_le (a b : ℝ) (hb : 0 < b) (hab : |a| ≤ b) (β₁ β₂ : ℝ)
    (w w' : ℤ × ℤ) (W : ℝ)
    (hw1 : |(w.1 : ℝ)| ≤ W) (hw2 : |(w.2 : ℝ)| ≤ W)
    (hw1' : |(w'.1 : ℝ)| ≤ W) (hw2' : |(w'.2 : ℝ)| ≤ W)
    (N : ℕ) (hN : 92 * W + 92 ≤ (N : ℝ)) :
    ((mixedCells N (cellSet a b β₁ β₂ w w')).card : ℝ) ≤ (N : ℝ) ^ 2 * (250000 * (W + 1)) := by
  have hW : 0 ≤ W := le_trans (abs_nonneg _) hw1
  have hNpos : (0 : ℝ) < N := by linarith
  have hN32 : 32 * W + 32 ≤ (N : ℝ) := by linarith
  have hc := (Finset.card_le_card (mixed_cellSet_sub a b hb hab β₁ β₂ w w' W hw1 hw2 hw1'
    hw2' N hN)).trans ((Finset.card_union_le _ _).trans
    (add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)))
  have hcR : ((mixedCells N (cellSet a b β₁ β₂ w w')).card : ℝ) ≤
      ((mixedCells N (boxSet a b w)).card : ℝ) + ((mixedCells N (boxSet a b w')).card : ℝ) +
        (((Ucell N a b w w' (874 * W / N) β₁).card : ℝ) +
          ((Ucell N a b w w' (874 * W / N) β₂).card : ℝ)) := by
    exact_mod_cast hc
  have u1 := mixed_boxSet_le' a b hb hab w W hw1 hw2 N hN32
  have u2 := mixed_boxSet_le' a b hb hab w' W hw1' hw2' N hN32
  have u3 := Ucell_card N a b w w' W β₁ hW hNpos
  have u4 := Ucell_card N a b w w' W β₂ hW hNpos
  have hsq : 0 ≤ (N : ℝ) ^ 2 := sq_nonneg _
  nlinarith [mul_nonneg hsq hW]


/-! ## Counting helpers -/

theorem card_biUnion_le_mul {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    (B : ℝ) (hB : ∀ x ∈ s, ((t x).card : ℝ) ≤ B) :
    ((s.biUnion t).card : ℝ) ≤ (s.card : ℝ) * B := by
  calc ((s.biUnion t).card : ℝ) ≤ ((∑ x ∈ s, (t x).card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ = ∑ x ∈ s, ((t x).card : ℝ) := by push_cast; rfl
    _ ≤ ∑ _x ∈ s, B := Finset.sum_le_sum hB
    _ = (s.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]

/-! ## The second ratio -/

/-- The second ratio `ρ₂(w) = -r_rel w r + (a/b) / (F1 w · F2 w)` (modulo one). -/
def rho2 (a b : ℝ) (w : ℤ × ℤ) (q : ℝ × ℝ × ℝ) : ℝ :=
  -r_rel w q.2.2 + (a / b) / (F1 w q * F2 a b w q)

/-- Its value at the corner of the cell `(i₁, i₂, i₃)`. -/
def rc (N : ℕ) (a b : ℝ) (w : ℤ × ℤ) (i₁ i₂ i₃ : ℕ) : ℝ :=
  -r_rel w ((i₃ : ℝ) / N) + (a / b) / (c1 N w i₁ i₃ * c2 N a b w i₁ i₂ i₃)

/-- `ρ₂(r) - ρ₂(r') = (s t₀)² (r' - r) / (G G')` with `G = s t₀ τ - (a/b) w₂`. -/
theorem rho2_sub (a b s t₀ r r' : ℝ) (w : ℤ × ℤ) (hw : Int.gcd w.1 w.2 = 1) (hb : b ≠ 0)
    (hs : s ≠ 0) (h1 : (w.1 : ℝ) + r * (w.2 : ℝ) ≠ 0) (h2 : (w.1 : ℝ) + r' * (w.2 : ℝ) ≠ 0)
    (hG : s * t₀ * ((w.1 : ℝ) + r * (w.2 : ℝ)) - (a / b) * (w.2 : ℝ) ≠ 0)
    (hG' : s * t₀ * ((w.1 : ℝ) + r' * (w.2 : ℝ)) - (a / b) * (w.2 : ℝ) ≠ 0) :
    (-r_rel w r + (a / b) / ((s * ((w.1 : ℝ) + r * (w.2 : ℝ))) *
        (t₀ * ((w.1 : ℝ) + r * (w.2 : ℝ)) - (a / (b * s)) * (w.2 : ℝ)))) -
      (-r_rel w r' + (a / b) / ((s * ((w.1 : ℝ) + r' * (w.2 : ℝ))) *
        (t₀ * ((w.1 : ℝ) + r' * (w.2 : ℝ)) - (a / (b * s)) * (w.2 : ℝ)))) =
      (s * t₀) ^ 2 * (r' - r) /
        ((s * t₀ * ((w.1 : ℝ) + r * (w.2 : ℝ)) - (a / b) * (w.2 : ℝ)) *
          (s * t₀ * ((w.1 : ℝ) + r' * (w.2 : ℝ)) - (a / b) * (w.2 : ℝ))) := by
  have hr := G14_r_rel_sub w hw r r' h1 h2
  have e1 : (s * ((w.1 : ℝ) + r * (w.2 : ℝ))) *
      (t₀ * ((w.1 : ℝ) + r * (w.2 : ℝ)) - (a / (b * s)) * (w.2 : ℝ)) =
      ((w.1 : ℝ) + r * (w.2 : ℝ)) *
        (s * t₀ * ((w.1 : ℝ) + r * (w.2 : ℝ)) - (a / b) * (w.2 : ℝ)) := by
    field_simp
  have e2 : (s * ((w.1 : ℝ) + r' * (w.2 : ℝ))) *
      (t₀ * ((w.1 : ℝ) + r' * (w.2 : ℝ)) - (a / (b * s)) * (w.2 : ℝ)) =
      ((w.1 : ℝ) + r' * (w.2 : ℝ)) *
        (s * t₀ * ((w.1 : ℝ) + r' * (w.2 : ℝ)) - (a / b) * (w.2 : ℝ)) := by
    field_simp
  rw [e1, e2]
  have key : (-r_rel w r + (a / b) / (((w.1 : ℝ) + r * (w.2 : ℝ)) *
        (s * t₀ * ((w.1 : ℝ) + r * (w.2 : ℝ)) - (a / b) * (w.2 : ℝ)))) -
      (-r_rel w r' + (a / b) / (((w.1 : ℝ) + r' * (w.2 : ℝ)) *
        (s * t₀ * ((w.1 : ℝ) + r' * (w.2 : ℝ)) - (a / b) * (w.2 : ℝ)))) =
      -(r_rel w r - r_rel w r') +
        ((a / b) / (((w.1 : ℝ) + r * (w.2 : ℝ)) *
          (s * t₀ * ((w.1 : ℝ) + r * (w.2 : ℝ)) - (a / b) * (w.2 : ℝ))) -
         (a / b) / (((w.1 : ℝ) + r' * (w.2 : ℝ)) *
          (s * t₀ * ((w.1 : ℝ) + r' * (w.2 : ℝ)) - (a / b) * (w.2 : ℝ)))) := by ring
  rw [key, hr]
  generalize hν : a / b = ν at *
  set τ := (w.1 : ℝ) + r * (w.2 : ℝ) with hτ
  set τ' := (w.1 : ℝ) + r' * (w.2 : ℝ) with hτ'
  set G := s * t₀ * τ - ν * (w.2 : ℝ) with hGd
  set G' := s * t₀ * τ' - ν * (w.2 : ℝ) with hGd'
  rw [eq_div_iff (mul_ne_zero hG hG')]
  field_simp
  rw [hGd, hGd', hτ, hτ']
  ring

theorem rho2_close (a b : ℝ) (hb : 0 < b) (hab : |a| ≤ b) (w : ℤ × ℤ)
    (hw : Int.gcd w.1 w.2 = 1) (W : ℝ) (hw1 : |(w.1 : ℝ)| ≤ W) (hw2 : |(w.2 : ℝ)| ≤ W)
    (N : ℕ) (hN : 92 * W + 92 ≤ (N : ℝ)) (i : ℕ × ℕ × ℕ) (hi1 : i.1 < N) (hi2 : i.2.1 < N)
    (hi3 : i.2.2 < N) (q : ℝ × ℝ × ℝ) (hq : q ∈ cellBox N i) (hqw : q ∈ boxSet a b w) :
    |rho2 a b w q - rc N a b w i.1 i.2.1 i.2.2| ≤ 4008 * (W + 1) / N := by
  have hW : 0 ≤ W := le_trans (abs_nonneg _) hw1
  have hNpos : (0 : ℝ) < N := by linarith
  obtain ⟨hcl, hc1, hc2, -, -⟩ :=
    cell_close a b hb hab w w W hw1 hw2 hw1 hw2 N hN i hi1 hi2 hi3 q hq hqw hqw
  have hl0 := G13_l0_ge a b w W hw2 N (by linarith) i hi1 hi2 hi3 q hq hqw
  obtain ⟨hq1a, -, hq1_16, hq1b, -, -, -, -, -, h10, h11, -, -⟩ :=
    G13_cell_bounds N hNpos i hi1 hi2 hi3 q hq
  have hbox := (mem_boxSet_iff a b w q).mp hqw
  have hlq : (1 : ℝ) / 16 ≤ (w.1 : ℝ) + q.2.2 * (w.2 : ℝ) := by
    have hF1 : 1 ≤ q.1 * ((w.1 : ℝ) + q.2.2 * (w.2 : ℝ)) := hbox.1
    by_contra hc
    push Not at hc
    have hq0 : 0 < q.1 := by linarith
    nlinarith [mul_pos hq0 (by linarith : (0 : ℝ) < 1 / 16 - ((w.1 : ℝ) + q.2.2 * (w.2 : ℝ)))]
  have hdr : |q.2.2 - (i.2.2 : ℝ) / N| ≤ 1 / N := by
    rw [abs_of_nonneg (by linarith)]; linarith
  have hτp : 0 < ((w.1 : ℝ) + q.2.2 * (w.2 : ℝ)) * ((w.1 : ℝ) + ((i.2.2 : ℝ) / N) * (w.2 : ℝ)) :=
    mul_pos (by linarith) (by linarith)
  have hτlo : (1 : ℝ) / 512 ≤
      ((w.1 : ℝ) + q.2.2 * (w.2 : ℝ)) * ((w.1 : ℝ) + ((i.2.2 : ℝ) / N) * (w.2 : ℝ)) := by
    nlinarith
  have hrrel : |r_rel w q.2.2 - r_rel w ((i.2.2 : ℝ) / N)| ≤ 512 / N := by
    rw [G14_r_rel_sub w hw q.2.2 ((i.2.2 : ℝ) / N) (by linarith) (by linarith),
      abs_div, abs_of_pos hτp, div_le_iff₀ hτp]
    calc |q.2.2 - (i.2.2 : ℝ) / N| ≤ 1 / N := hdr
      _ = 512 / N * ((1 : ℝ) / 512) := by ring
      _ ≤ 512 / N * (((w.1 : ℝ) + q.2.2 * (w.2 : ℝ)) *
            ((w.1 : ℝ) + ((i.2.2 : ℝ) / N) * (w.2 : ℝ))) := by gcongr
  set P1 := F1 w q * F2 a b w q
  set P2 := c1 N w i.1 i.2.2 * c2 N a b w i.1 i.2.1 i.2.2
  have hP1 : 1 ≤ P1 := by
    have h1 := hbox.1; have h3 := hbox.2.2.1; nlinarith
  have hP2 : (1 : ℝ) / 4 ≤ P2 := by nlinarith
  have hP1P2 : (1 : ℝ) / 4 ≤ P1 * P2 := by nlinarith
  have hP1P2pos : 0 < P1 * P2 := by linarith
  have hab1 : |a / b| ≤ 1 := by
    rw [abs_div, abs_of_pos hb]; exact div_le_one_of_le₀ hab hb.le
  have hfrac : |(a / b) / P1 - (a / b) / P2| ≤ 3496 * W / N := by
    have e : (a / b) / P1 - (a / b) / P2 = (a / b) * (P2 - P1) / (P1 * P2) := by
      rw [div_sub_div _ _ (by linarith) (by linarith)]; ring
    rw [e, abs_div, abs_mul, abs_of_pos hP1P2pos, div_le_iff₀ hP1P2pos,
      abs_sub_comm]
    calc |a / b| * |P1 - P2| ≤ 1 * (874 * W / N) :=
          mul_le_mul hab1 hcl (abs_nonneg _) zero_le_one
      _ = 3496 * W / N * ((1 : ℝ) / 4) := by ring
      _ ≤ 3496 * W / N * (P1 * P2) := by gcongr
  have hkey : rho2 a b w q - rc N a b w i.1 i.2.1 i.2.2 =
      -(r_rel w q.2.2 - r_rel w ((i.2.2 : ℝ) / N)) + ((a / b) / P1 - (a / b) / P2) := by
    unfold rho2 rc; ring
  rw [hkey]
  calc |-(r_rel w q.2.2 - r_rel w ((i.2.2 : ℝ) / N)) + ((a / b) / P1 - (a / b) / P2)|
      ≤ |-(r_rel w q.2.2 - r_rel w ((i.2.2 : ℝ) / N))| + |(a / b) / P1 - (a / b) / P2| :=
        abs_add_le _ _
    _ = |r_rel w q.2.2 - r_rel w ((i.2.2 : ℝ) / N)| + |(a / b) / P1 - (a / b) / P2| := by
        rw [abs_neg]
    _ ≤ 512 / N + 3496 * W / N := by linarith
    _ ≤ 4008 * (W + 1) / N := by
        rw [← add_div]; apply div_le_div_of_nonneg_right _ hNpos.le; linarith

set_option maxHeartbeats 1000000 in
theorem rc_sep (a b : ℝ) (hb : b ≠ 0) (w : ℤ × ℤ) (hw : Int.gcd w.1 w.2 = 1)
    (N : ℕ) (hN : (0 : ℝ) < N) (i₁ i₂ j j' : ℕ) (hj : j ≤ j')
    (hτ : (1 : ℝ) / 32 ≤ (w.1 : ℝ) + ((j : ℝ) / N) * (w.2 : ℝ))
    (hτ' : (1 : ℝ) / 32 ≤ (w.1 : ℝ) + ((j' : ℝ) / N) * (w.2 : ℝ))
    (hc2 : (1 : ℝ) / 2 ≤ c2 N a b w i₁ i₂ j ∧ c2 N a b w i₁ i₂ j ≤ 3)
    (hc2' : (1 : ℝ) / 2 ≤ c2 N a b w i₁ i₂ j' ∧ c2 N a b w i₁ i₂ j' ≤ 3) :
    ((j' : ℝ) - (j : ℝ)) * (1 / (9 * (N : ℝ))) ≤
      |rc N a b w i₁ i₂ j' - rc N a b w i₁ i₂ j| := by
  set s := 1 + 15 * (i₁ : ℝ) / N with hs_def
  set t₀ := 1 + (i₂ : ℝ) / N with ht0_def
  have hs1 : 1 ≤ s := by
    have : 0 ≤ 15 * (i₁ : ℝ) / N := by positivity
    linarith
  have ht1 : 1 ≤ t₀ := by
    have : 0 ≤ (i₂ : ℝ) / N := by positivity
    linarith
  have hs0 : 0 < s := by linarith
  have hGeq : s * t₀ * ((w.1 : ℝ) + ((j : ℝ) / N) * (w.2 : ℝ)) - (a / b) * (w.2 : ℝ) =
      s * c2 N a b w i₁ i₂ j := by
    unfold c2; rw [← hs_def, ← ht0_def]; field_simp
  have hGeq' : s * t₀ * ((w.1 : ℝ) + ((j' : ℝ) / N) * (w.2 : ℝ)) - (a / b) * (w.2 : ℝ) =
      s * c2 N a b w i₁ i₂ j' := by
    unfold c2; rw [← hs_def, ← ht0_def]; field_simp
  have hGpos : 0 < s * t₀ * ((w.1 : ℝ) + ((j : ℝ) / N) * (w.2 : ℝ)) - (a / b) * (w.2 : ℝ) := by
    rw [hGeq]; nlinarith [hc2.1]
  have hGpos' : 0 < s * t₀ * ((w.1 : ℝ) + ((j' : ℝ) / N) * (w.2 : ℝ)) - (a / b) * (w.2 : ℝ) := by
    rw [hGeq']; nlinarith [hc2'.1]
  have hsub := rho2_sub a b s t₀ ((j : ℝ) / N) ((j' : ℝ) / N) w hw hb hs0.ne'
    (by linarith) (by linarith) hGpos.ne' hGpos'.ne'
  have hrc : rc N a b w i₁ i₂ j - rc N a b w i₁ i₂ j' =
      (s * t₀) ^ 2 * ((j' : ℝ) / N - (j : ℝ) / N) /
        ((s * c2 N a b w i₁ i₂ j) * (s * c2 N a b w i₁ i₂ j')) := by
    rw [← hGeq, ← hGeq']
    simpa only [rc, c1, c2, ← hs_def, ← ht0_def] using hsub
  have hjj : (0 : ℝ) ≤ (j' : ℝ) - (j : ℝ) := by
    have : (j : ℝ) ≤ (j' : ℝ) := by exact_mod_cast hj
    linarith
  have hden : (s * c2 N a b w i₁ i₂ j) * (s * c2 N a b w i₁ i₂ j') ≤ 9 * s ^ 2 := by
    have h1 : s * c2 N a b w i₁ i₂ j ≤ 3 * s := by nlinarith [hc2.2]
    have h2 : s * c2 N a b w i₁ i₂ j' ≤ 3 * s := by nlinarith [hc2'.2]
    have h10 : 0 ≤ s * c2 N a b w i₁ i₂ j := by nlinarith [hc2.1]
    have h20 : 0 ≤ s * c2 N a b w i₁ i₂ j' := by nlinarith [hc2'.1]
    calc (s * c2 N a b w i₁ i₂ j) * (s * c2 N a b w i₁ i₂ j') ≤ (3 * s) * (3 * s) :=
          mul_le_mul h1 h2 h20 (by linarith)
      _ = 9 * s ^ 2 := by ring
  have hdenpos : 0 < (s * c2 N a b w i₁ i₂ j) * (s * c2 N a b w i₁ i₂ j') := by
    rw [← hGeq, ← hGeq']; exact mul_pos hGpos hGpos'
  have hst : s ^ 2 ≤ (s * t₀) ^ 2 := by
    have ht2 : 1 ≤ t₀ ^ 2 := one_le_pow₀ ht1
    rw [mul_pow]
    calc s ^ 2 = s ^ 2 * 1 := (mul_one _).symm
      _ ≤ s ^ 2 * t₀ ^ 2 := mul_le_mul_of_nonneg_left ht2 (sq_nonneg s)
  have hpos : ((j' : ℝ) - (j : ℝ)) * (1 / (9 * (N : ℝ))) ≤
      rc N a b w i₁ i₂ j - rc N a b w i₁ i₂ j' := by
    rw [hrc, le_div_iff₀ hdenpos]
    have e1 : (j' : ℝ) / N - (j : ℝ) / N = ((j' : ℝ) - (j : ℝ)) / N := by ring
    rw [e1]
    have h1 : ((j' : ℝ) - (j : ℝ)) * (1 / (9 * (N : ℝ))) *
          ((s * c2 N a b w i₁ i₂ j) * (s * c2 N a b w i₁ i₂ j')) ≤
        ((j' : ℝ) - (j : ℝ)) * (1 / (9 * (N : ℝ))) * (9 * s ^ 2) :=
      mul_le_mul_of_nonneg_left hden (by positivity)
    have e2 : ((j' : ℝ) - (j : ℝ)) * (1 / (9 * (N : ℝ))) * (9 * s ^ 2) =
        s ^ 2 * (((j' : ℝ) - (j : ℝ)) / N) := by field_simp
    have h2 : s ^ 2 * (((j' : ℝ) - (j : ℝ)) / N) ≤
        (s * t₀) ^ 2 * (((j' : ℝ) - (j : ℝ)) / N) :=
      mul_le_mul_of_nonneg_right hst (by positivity)
    linarith
  rw [abs_sub_comm]
  exact hpos.trans (le_abs_self _)

theorem rc_osc (a b : ℝ) (hb : 0 < b) (hab : |a| ≤ b) (w : ℤ × ℤ)
    (hw : Int.gcd w.1 w.2 = 1) (N : ℕ) (hN : (0 : ℝ) < N) (i₁ i₂ j j' : ℕ)
    (hj : j < N) (hj' : j' < N)
    (hτ : (1 : ℝ) / 32 ≤ (w.1 : ℝ) + ((j : ℝ) / N) * (w.2 : ℝ))
    (hτ' : (1 : ℝ) / 32 ≤ (w.1 : ℝ) + ((j' : ℝ) / N) * (w.2 : ℝ))
    (hc1 : (1 : ℝ) / 2 ≤ c1 N w i₁ j) (hc1' : (1 : ℝ) / 2 ≤ c1 N w i₁ j')
    (hc2 : (1 : ℝ) / 2 ≤ c2 N a b w i₁ i₂ j) (hc2' : (1 : ℝ) / 2 ≤ c2 N a b w i₁ i₂ j') :
    |rc N a b w i₁ i₂ j - rc N a b w i₁ i₂ j'| ≤ 1028 := by
  have hj1 : (j : ℝ) / N ≤ 1 := by
    rw [div_le_one hN]; exact_mod_cast hj.le
  have hj1' : (j' : ℝ) / N ≤ 1 := by
    rw [div_le_one hN]; exact_mod_cast hj'.le
  have hdiff : |(j : ℝ) / N - (j' : ℝ) / N| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [div_nonneg (Nat.cast_nonneg j) hN.le,
      div_nonneg (Nat.cast_nonneg j') hN.le]
  have hτp : 0 < ((w.1 : ℝ) + ((j : ℝ) / N) * (w.2 : ℝ)) *
      ((w.1 : ℝ) + ((j' : ℝ) / N) * (w.2 : ℝ)) := mul_pos (by linarith) (by linarith)
  have hτlo : (1 : ℝ) / 1024 ≤ ((w.1 : ℝ) + ((j : ℝ) / N) * (w.2 : ℝ)) *
      ((w.1 : ℝ) + ((j' : ℝ) / N) * (w.2 : ℝ)) := by nlinarith
  have hrrel : |r_rel w ((j : ℝ) / N) - r_rel w ((j' : ℝ) / N)| ≤ 1024 := by
    rw [G14_r_rel_sub w hw ((j : ℝ) / N) ((j' : ℝ) / N) (by linarith) (by linarith),
      abs_div, abs_of_pos hτp, div_le_iff₀ hτp]
    linarith
  have hab1 : |a / b| ≤ 1 := by
    rw [abs_div, abs_of_pos hb]; exact div_le_one_of_le₀ hab hb.le
  have invbd : ∀ z : ℝ, (1 : ℝ) / 4 ≤ z → 0 ≤ 1 / z ∧ 1 / z ≤ 4 := by
    intro z hz
    exact ⟨by positivity, by rw [div_le_iff₀ (by linarith)]; linarith⟩
  have hf1 := invbd (c1 N w i₁ j * c2 N a b w i₁ i₂ j) (by nlinarith)
  have hf2 := invbd (c1 N w i₁ j' * c2 N a b w i₁ i₂ j') (by nlinarith)
  have hfdiff : |(a / b) / (c1 N w i₁ j * c2 N a b w i₁ i₂ j) -
      (a / b) / (c1 N w i₁ j' * c2 N a b w i₁ i₂ j')| ≤ 4 := by
    have heq : (a / b) / (c1 N w i₁ j * c2 N a b w i₁ i₂ j) -
        (a / b) / (c1 N w i₁ j' * c2 N a b w i₁ i₂ j') =
        (a / b) * (1 / (c1 N w i₁ j * c2 N a b w i₁ i₂ j) -
          1 / (c1 N w i₁ j' * c2 N a b w i₁ i₂ j')) := by ring
    rw [heq, abs_mul]
    have hd : |1 / (c1 N w i₁ j * c2 N a b w i₁ i₂ j) -
        1 / (c1 N w i₁ j' * c2 N a b w i₁ i₂ j')| ≤ 4 := by
      rw [abs_le]; constructor <;> linarith
    calc _ ≤ 1 * 4 := mul_le_mul hab1 hd (abs_nonneg _) zero_le_one
      _ = 4 := by norm_num
  have hkey : rc N a b w i₁ i₂ j - rc N a b w i₁ i₂ j' =
      -(r_rel w ((j : ℝ) / N) - r_rel w ((j' : ℝ) / N)) +
        ((a / b) / (c1 N w i₁ j * c2 N a b w i₁ i₂ j) -
          (a / b) / (c1 N w i₁ j' * c2 N a b w i₁ i₂ j')) := by
    unfold rc; ring
  rw [hkey]
  calc |-(r_rel w ((j : ℝ) / N) - r_rel w ((j' : ℝ) / N)) +
        ((a / b) / (c1 N w i₁ j * c2 N a b w i₁ i₂ j) -
          (a / b) / (c1 N w i₁ j' * c2 N a b w i₁ i₂ j'))|
      ≤ |-(r_rel w ((j : ℝ) / N) - r_rel w ((j' : ℝ) / N))| +
        |(a / b) / (c1 N w i₁ j * c2 N a b w i₁ i₂ j) -
          (a / b) / (c1 N w i₁ j' * c2 N a b w i₁ i₂ j')| := abs_add_le _ _
    _ = |r_rel w ((j : ℝ) / N) - r_rel w ((j' : ℝ) / N)| +
        |(a / b) / (c1 N w i₁ j * c2 N a b w i₁ i₂ j) -
          (a / b) / (c1 N w i₁ j' * c2 N a b w i₁ i₂ j')| := by rw [abs_neg]
    _ ≤ 1024 + 4 := by linarith
    _ = 1028 := by norm_num

/-! ## The third test on `ρ₂` -/

/-- The third test `E (ρ₂ w)`, relaxed outside `boxSet a b w`. -/
def extSet (a b : ℝ) (w : ℤ × ℤ) (E : ℝ → Prop) : Set (ℝ × ℝ × ℝ) :=
  {q | q ∈ boxSet a b w → E (rho2 a b w q)}

/-- The active third indices `j ∈ range N` of a column `(i₁, i₂)`. -/
def Sext (N : ℕ) (a b : ℝ) (w : ℤ × ℤ) (i₁ i₂ : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun j =>
    (1 : ℝ) / 32 ≤ (w.1 : ℝ) + ((j : ℝ) / N) * (w.2 : ℝ) ∧
    (1 : ℝ) / 2 ≤ c1 N w i₁ j ∧
    (1 : ℝ) / 2 ≤ c2 N a b w i₁ i₂ j ∧
    c2 N a b w i₁ i₂ j ≤ 3)

/-- The bad third indices in column `(i₁, i₂)` whose `rc` lands within `δ` of `Z + ℤ`. -/
def UextCol (N : ℕ) (a b : ℝ) (w : ℤ × ℤ) (Z : Finset ℝ) (δ : ℝ) (i₁ i₂ : ℕ) : Finset ℕ :=
  if h : (Sext N a b w i₁ i₂).Nonempty then
    let j₀ := (Sext N a b w i₁ i₂).min' h
    Z.biUnion (fun z =>
      (Finset.Icc (⌊rc N a b w i₁ i₂ j₀ - z⌋ - 1073)
        (⌊rc N a b w i₁ i₂ j₀ - z⌋ + 1073)).biUnion (fun m =>
        (Sext N a b w i₁ i₂).filter (fun j => |rc N a b w i₁ i₂ j - (z + (m : ℝ))| ≤ δ)))
  else ∅

/-- All cells covered by `UextCol`. -/
def Uext (N : ℕ) (a b : ℝ) (w : ℤ × ℤ) (Z : Finset ℝ) (δ : ℝ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range N ×ˢ Finset.range N).biUnion (fun p =>
    (UextCol N a b w Z δ p.1 p.2).image (fun j => (p.1, p.2, j)))

theorem UextCol_card (N : ℕ) (a b : ℝ) (hb : b ≠ 0) (w : ℤ × ℤ) (hw : Int.gcd w.1 w.2 = 1)
    (Z : Finset ℝ) (W : ℝ) (hW : 0 ≤ W) (hN : (0 : ℝ) < N) (i₁ i₂ : ℕ) :
    ((UextCol N a b w Z (4008 * (W + 1) / N) i₁ i₂).card : ℝ) ≤
      (Z.card : ℝ) * (160000000 * (W + 1)) := by
  unfold UextCol
  split_ifs with hne
  · set j₀ := (Sext N a b w i₁ i₂).min' hne
    refine card_biUnion_le_mul Z _ (160000000 * (W + 1)) fun z _ => ?_
    set I := Finset.Icc (⌊rc N a b w i₁ i₂ j₀ - z⌋ - 1073)
      (⌊rc N a b w i₁ i₂ j₀ - z⌋ + 1073)
    have hIcard : (I.card : ℝ) = 2147 := by
      have : I.card = 2147 := by
        simp only [I, Int.card_Icc]; omega
      exact_mod_cast this
    have hper : ∀ m ∈ I,
        (((Sext N a b w i₁ i₂).filter (fun j =>
            |rc N a b w i₁ i₂ j - (z + (m : ℝ))| ≤ 4008 * (W + 1) / N)).card : ℝ) ≤
          72144 * (W + 1) + 1 := by
      intro m _
      have hσ : (0 : ℝ) < 1 / (9 * (N : ℝ)) := by positivity
      have hδ : (0 : ℝ) ≤ 4008 * (W + 1) / N := by positivity
      have hsep := count_sep (Sext N a b w i₁ i₂) (rc N a b w i₁ i₂)
        (1 / (9 * (N : ℝ))) (z + (m : ℝ)) (4008 * (W + 1) / N) hσ hδ (fun j hj j' hj' hle => by
          obtain ⟨-, hτ, -, hc2l, hc2u⟩ := Finset.mem_filter.mp hj
          obtain ⟨-, hτ', -, hc2l', hc2u'⟩ := Finset.mem_filter.mp hj'
          exact rc_sep a b hb w hw N hN i₁ i₂ j j' hle hτ hτ' ⟨hc2l, hc2u⟩ ⟨hc2l', hc2u'⟩)
      have heq : 2 * (4008 * (W + 1) / (N : ℝ)) / (1 / (9 * (N : ℝ))) = 72144 * (W + 1) := by
        field_simp; ring
      linarith
    calc ((I.biUnion _).card : ℝ) ≤ (I.card : ℝ) * (72144 * (W + 1) + 1) :=
          card_biUnion_le_mul I _ _ hper
      _ = 2147 * (72144 * (W + 1) + 1) := by rw [hIcard]
      _ ≤ 160000000 * (W + 1) := by nlinarith
  · simp only [Finset.card_empty, Nat.cast_zero]; positivity

theorem Uext_card (N : ℕ) (a b : ℝ) (hb : b ≠ 0) (w : ℤ × ℤ) (hw : Int.gcd w.1 w.2 = 1)
    (Z : Finset ℝ) (W : ℝ) (hW : 0 ≤ W) (hN : (0 : ℝ) < N) :
    ((Uext N a b w Z (4008 * (W + 1) / N)).card : ℝ) ≤
      (N : ℝ) ^ 2 * ((Z.card : ℝ) * (160000000 * (W + 1))) := by
  unfold Uext
  have hcard : (((Finset.range N ×ˢ Finset.range N).card : ℕ) : ℝ) = (N : ℝ) ^ 2 := by
    rw [Finset.card_product, Finset.card_range]; push_cast; ring
  calc ((Uext N a b w Z (4008 * (W + 1) / N)).card : ℝ)
      ≤ ((Finset.range N ×ˢ Finset.range N).card : ℝ) *
          ((Z.card : ℝ) * (160000000 * (W + 1))) := by
        refine card_biUnion_le_mul _ _ _ fun p _ => ?_
        exact le_trans (by exact_mod_cast Finset.card_image_le)
          (UextCol_card N a b hb w hw Z W hW hN p.1 p.2)
    _ = _ := by rw [hcard]

theorem mixed_extSet_sub (a b : ℝ) (hb : 0 < b) (hab : |a| ≤ b) (w : ℤ × ℤ)
    (hw : Int.gcd w.1 w.2 = 1) (W : ℝ) (hw1 : |(w.1 : ℝ)| ≤ W) (hw2 : |(w.2 : ℝ)| ≤ W)
    (E : ℝ → Prop) (Z : Finset ℝ)
    (hZ : ∀ ρ ρ' : ℝ, ρ ≤ ρ' → (∀ z ∈ Z, ∀ m : ℤ, ¬ (ρ ≤ z + (m : ℝ) ∧ z + (m : ℝ) ≤ ρ')) →
      (E ρ ↔ E ρ'))
    (N : ℕ) (hN : 92 * W + 92 ≤ (N : ℝ)) :
    mixedCells N (extSet a b w E) ⊆
      mixedCells N (boxSet a b w) ∪ Uext N a b w Z (4008 * (W + 1) / N) := by
  have hW : 0 ≤ W := le_trans (abs_nonneg _) hw1
  have hNpos : (0 : ℝ) < N := by linarith
  intro i hi
  unfold mixedCells at hi
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_range,
    Finset.mem_range, Finset.mem_range] at hi
  obtain ⟨⟨hi1, hi2, hi3⟩, ⟨q1, hq1c, hq1s⟩, ⟨q2, hq2c, hq2s⟩⟩ := hi
  have hq2s' : ¬ (q2 ∈ boxSet a b w → E (rho2 a b w q2)) := hq2s
  push Not at hq2s'
  obtain ⟨hb2, hnE2⟩ := hq2s'
  have hrange : i ∈ Finset.range N ×ˢ (Finset.range N ×ˢ Finset.range N) := by
    rw [Finset.mem_product, Finset.mem_product, Finset.mem_range, Finset.mem_range,
      Finset.mem_range]
    exact ⟨hi1, hi2, hi3⟩
  by_cases hb1 : q1 ∈ boxSet a b w
  · apply Finset.mem_union_right
    have hE1 : E (rho2 a b w q1) := hq1s hb1
    have hcl1 := rho2_close a b hb hab w hw W hw1 hw2 N hN i hi1 hi2 hi3 q1 hq1c hb1
    have hcl2 := rho2_close a b hb hab w hw W hw1 hw2 N hN i hi1 hi2 hi3 q2 hq2c hb2
    obtain ⟨-, hc1, hc2l, hc2u, -⟩ :=
      cell_close a b hb hab w w W hw1 hw2 hw1 hw2 N hN i hi1 hi2 hi3 q1 hq1c hb1 hb1
    have hl0 := G13_l0_ge a b w W hw2 N (by linarith) i hi1 hi2 hi3 q1 hq1c hb1
    have hjmem : i.2.2 ∈ Sext N a b w i.1 i.2.1 := by
      unfold Sext; rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨hi3, hl0, hc1, hc2l, hc2u⟩
    have hne : (Sext N a b w i.1 i.2.1).Nonempty := ⟨i.2.2, hjmem⟩
    have hex : ∃ z ∈ Z, ∃ m : ℤ,
        min (rho2 a b w q1) (rho2 a b w q2) ≤ z + (m : ℝ) ∧
        z + (m : ℝ) ≤ max (rho2 a b w q1) (rho2 a b w q2) := by
      by_contra hno
      push Not at hno
      have hiff := hZ (min (rho2 a b w q1) (rho2 a b w q2))
        (max (rho2 a b w q1) (rho2 a b w q2)) (min_le_max)
        (fun z hz m h => (hno z hz m h.1).not_ge h.2)
      rcases le_total (rho2 a b w q1) (rho2 a b w q2) with hle | hle
      · rw [min_eq_left hle, max_eq_right hle] at hiff
        exact hnE2 (hiff.mp hE1)
      · rw [min_eq_right hle, max_eq_left hle] at hiff
        exact hnE2 (hiff.mpr hE1)
    obtain ⟨z, hzZ, m, hm1, hm2⟩ := hex
    have a1 := abs_le.mp hcl1
    have a2 := abs_le.mp hcl2
    have hdist : |rc N a b w i.1 i.2.1 i.2.2 - (z + (m : ℝ))| ≤ 4008 * (W + 1) / N := by
      have hlo : rc N a b w i.1 i.2.1 i.2.2 - 4008 * (W + 1) / N ≤ z + (m : ℝ) := by
        have : rc N a b w i.1 i.2.1 i.2.2 - 4008 * (W + 1) / N ≤
            min (rho2 a b w q1) (rho2 a b w q2) := le_min (by linarith) (by linarith)
        linarith
      have hhi : z + (m : ℝ) ≤ rc N a b w i.1 i.2.1 i.2.2 + 4008 * (W + 1) / N := by
        have : max (rho2 a b w q1) (rho2 a b w q2) ≤
            rc N a b w i.1 i.2.1 i.2.2 + 4008 * (W + 1) / N := max_le (by linarith) (by linarith)
        linarith
      rw [abs_le]; constructor <;> linarith
    set j₀ := (Sext N a b w i.1 i.2.1).min' hne
    have hj₀ := Finset.mem_filter.mp ((Sext N a b w i.1 i.2.1).min'_mem hne)
    have hj₀lt : j₀ < N := Finset.mem_range.mp hj₀.1
    have hosc := rc_osc a b hb hab w hw N hNpos i.1 i.2.1 i.2.2 j₀ hi3 hj₀lt
      hl0 hj₀.2.1 hc1 hj₀.2.2.1 hc2l hj₀.2.2.2.1
    have hδ44 : 4008 * (W + 1) / (N : ℝ) ≤ 44 := by
      rw [div_le_iff₀ hNpos]; linarith
    have hm_close : |(z + (m : ℝ)) - rc N a b w i.1 i.2.1 j₀| ≤ 1072 := by
      have a3 := abs_le.mp hdist
      have a4 := abs_le.mp hosc
      rw [abs_le]; constructor <;> linarith
    have hmI : m ∈ Finset.Icc (⌊rc N a b w i.1 i.2.1 j₀ - z⌋ - 1073)
        (⌊rc N a b w i.1 i.2.1 j₀ - z⌋ + 1073) := by
      have a5 := abs_le.mp hm_close
      have hfl1 := Int.floor_le (rc N a b w i.1 i.2.1 j₀ - z)
      have hfl2 := Int.lt_floor_add_one (rc N a b w i.1 i.2.1 j₀ - z)
      rw [Finset.mem_Icc]
      constructor
      · have : ((⌊rc N a b w i.1 i.2.1 j₀ - z⌋ - 1073 : ℤ) : ℝ) < (m : ℝ) := by
          push_cast; linarith
        exact le_of_lt (by exact_mod_cast this)
      · have : (m : ℝ) < ((⌊rc N a b w i.1 i.2.1 j₀ - z⌋ + 1073 : ℤ) : ℝ) := by
          push_cast; linarith
        exact le_of_lt (by exact_mod_cast this)
    unfold Uext
    rw [Finset.mem_biUnion]
    refine ⟨(i.1, i.2.1), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi1,
      Finset.mem_range.mpr hi2⟩, Finset.mem_image.mpr ⟨i.2.2, ?_, rfl⟩⟩
    unfold UextCol
    rw [dif_pos hne, Finset.mem_biUnion]
    refine ⟨z, hzZ, Finset.mem_biUnion.mpr ⟨m, hmI, Finset.mem_filter.mpr ⟨hjmem, hdist⟩⟩⟩
  · apply Finset.mem_union_left
    unfold mixedCells
    rw [Finset.mem_filter]
    exact ⟨hrange, ⟨q2, hq2c, hb2⟩, ⟨q1, hq1c, hb1⟩⟩

theorem mixed_extSet_le (a b : ℝ) (hb : 0 < b) (hab : |a| ≤ b) (w : ℤ × ℤ)
    (hw : Int.gcd w.1 w.2 = 1) (W : ℝ) (hw1 : |(w.1 : ℝ)| ≤ W) (hw2 : |(w.2 : ℝ)| ≤ W)
    (E : ℝ → Prop) (Z : Finset ℝ)
    (hZ : ∀ ρ ρ' : ℝ, ρ ≤ ρ' → (∀ z ∈ Z, ∀ m : ℤ, ¬ (ρ ≤ z + (m : ℝ) ∧ z + (m : ℝ) ≤ ρ')) →
      (E ρ ↔ E ρ'))
    (N : ℕ) (hN : 92 * W + 92 ≤ (N : ℝ)) :
    ((mixedCells N (extSet a b w E)).card : ℝ) ≤
      (N : ℝ) ^ 2 * (10000 * (W + 1) + (Z.card : ℝ) * (160000000 * (W + 1))) := by
  have hW : 0 ≤ W := le_trans (abs_nonneg _) hw1
  have hNpos : (0 : ℝ) < N := by linarith
  have hN32 : 32 * W + 32 ≤ (N : ℝ) := by linarith
  have hc := (Finset.card_le_card (mixed_extSet_sub a b hb hab w hw W hw1 hw2 E Z hZ N hN)).trans
    (Finset.card_union_le _ _)
  have hcR : ((mixedCells N (extSet a b w E)).card : ℝ) ≤
      ((mixedCells N (boxSet a b w)).card : ℝ) +
        ((Uext N a b w Z (4008 * (W + 1) / N)).card : ℝ) := by
    exact_mod_cast hc
  have u1 := mixed_boxSet_le' a b hb hab w W hw1 hw2 N hN32
  have u2 := Uext_card N a b hb.ne' w hw Z W hW hNpos
  linarith

/-! ## Measurability helpers -/

theorem measurable_F1 (w : ℤ × ℤ) : Measurable (F1 w) := by
  unfold F1
  exact measurable_fst.mul (measurable_const.add (measurable_snd.snd.mul measurable_const))

theorem measurable_F2 (a b : ℝ) (w : ℤ × ℤ) : Measurable (F2 a b w) := by
  unfold F2
  exact (measurable_snd.fst.mul
    (measurable_const.add (measurable_snd.snd.mul measurable_const))).sub
    ((measurable_const.div (measurable_const.mul measurable_fst)).mul measurable_const)

theorem measurable_rho2 (a b : ℝ) (w : ℤ × ℤ) : Measurable (rho2 a b w) := by
  unfold rho2
  exact ((G9b_r_rel_measurable w).comp measurable_snd.snd).neg.add
    (measurable_const.div ((measurable_F1 w).mul (measurable_F2 a b w)))

/-- A predicate on `ℝ` that changes truth value only across `Z + ℤ` (for finite `Z`) is
measurable: its truth set is the union of an open set and a countable set. -/
theorem measurableSet_of_switch (E : ℝ → Prop) (Z : Finset ℝ)
    (hZ : ∀ ρ ρ' : ℝ, ρ ≤ ρ' → (∀ z ∈ Z, ∀ m : ℤ, ¬ (ρ ≤ z + (m : ℝ) ∧ z + (m : ℝ) ≤ ρ')) →
      (E ρ ↔ E ρ')) :
    MeasurableSet {ρ : ℝ | E ρ} := by
  set S : Set ℝ := ⋃ z ∈ (Z : Set ℝ), ⋃ m : ℤ, {z + (m : ℝ)} with hS
  have hS_cnt : S.Countable :=
    Z.countable_toSet.biUnion fun _ _ => Set.countable_iUnion fun _ => Set.countable_singleton _
  have hOpen : IsOpen ({ρ : ℝ | E ρ} \ S) := by
    rw [Metric.isOpen_iff]
    intro x hx
    obtain ⟨hxE, hxS⟩ := hx
    have hnot : ∀ z ∈ Z, ∀ m : ℤ, x ≠ z + (m : ℝ) := by
      intro z hz m heq
      apply hxS
      exact Set.mem_biUnion hz (Set.mem_iUnion.mpr ⟨m, Set.mem_singleton_iff.mpr heq⟩)
    have hgap : ∀ z ∈ Z, ∃ ε : ℝ, 0 < ε ∧ ∀ m : ℤ, ε ≤ |x - (z + (m : ℝ))| := by
      intro z hz
      set k := ⌊x - z⌋
      have hk1 : (k : ℝ) ≤ x - z := Int.floor_le _
      have hk2 : x - z < (k : ℝ) + 1 := Int.lt_floor_add_one _
      have hne1 : x - z ≠ (k : ℝ) := fun h => hnot z hz k (by linarith)
      have h1 : 0 < x - z - (k : ℝ) := lt_of_le_of_ne (by linarith) (by intro h; exact hne1 (by linarith))
      have h2 : 0 < (k : ℝ) + 1 - (x - z) := by linarith
      refine ⟨min (x - z - (k : ℝ)) ((k : ℝ) + 1 - (x - z)), lt_min h1 h2, fun m => ?_⟩
      rcases le_or_gt m k with hm | hm
      · have hm' : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hm
        have : 0 ≤ x - (z + (m : ℝ)) := by linarith
        rw [abs_of_nonneg this]
        exact (min_le_left _ _).trans (by linarith)
      · have hm' : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hm
        have : x - (z + (m : ℝ)) ≤ 0 := by linarith
        rw [abs_of_nonpos this]
        exact (min_le_right _ _).trans (by linarith)
    choose εf hεf using hgap
    set ε : ℝ := if hne : Z.attach.Nonempty then
      Z.attach.inf' hne (fun z => εf z.1 z.2) else 1 with hε_def
    have hε_pos : 0 < ε := by
      rw [hε_def]
      split_ifs with hne
      · rw [Finset.lt_inf'_iff]
        intro z _
        exact (hεf z.1 z.2).1
      · exact one_pos
    have hε_le : ∀ z (hz : z ∈ Z), ε ≤ εf z hz := by
      intro z hz
      have hne : Z.attach.Nonempty := ⟨⟨z, hz⟩, Finset.mem_attach _ _⟩
      rw [hε_def, dif_pos hne]
      exact Finset.inf'_le (fun z : Z => εf z.1 z.2) (Finset.mem_attach _ ⟨z, hz⟩)
    refine ⟨ε, hε_pos, fun y hy => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hy
    have hyabs : |y - x| < ε := hy
    have hno : ∀ z ∈ Z, ∀ m : ℤ, ¬ (min x y ≤ z + (m : ℝ) ∧ z + (m : ℝ) ≤ max x y) := by
      intro z hz m ⟨h1, h2⟩
      have h3 := (hε_le z hz).trans ((hεf z hz).2 m)
      have h4 : |x - (z + (m : ℝ))| ≤ |y - x| := by
        rw [abs_le]
        rcases le_total x y with hxy | hyx
        · simp only [min_eq_left hxy, max_eq_right hxy] at h1 h2
          rw [abs_of_nonneg (by linarith)]
          constructor <;> linarith
        · simp only [min_eq_right hyx, max_eq_left hyx] at h1 h2
          rw [abs_of_nonpos (by linarith)]
          constructor <;> linarith
      linarith
    have hyS : y ∉ S := by
      intro hyS
      rw [hS] at hyS
      simp only [Set.mem_iUnion, Set.mem_singleton_iff, Finset.mem_coe] at hyS
      obtain ⟨z, hz, m, rfl⟩ := hyS
      exact hno z hz m ⟨min_le_right _ _, le_max_right _ _⟩
    have hyE : E y := by
      have hiff := hZ (min x y) (max x y) min_le_max hno
      rcases le_total x y with hxy | hyx
      · rw [min_eq_left hxy, max_eq_right hxy] at hiff; exact hiff.mp hxE
      · rw [min_eq_right hyx, max_eq_left hyx] at hiff; exact hiff.mpr hxE
    exact ⟨hyE, hyS⟩
  have heq : {ρ : ℝ | E ρ} = ({ρ : ℝ | E ρ} \ S) ∪ ({ρ : ℝ | E ρ} ∩ S) := by
    ext x; by_cases hx : x ∈ S <;> simp [hx]
  rw [heq]
  exact hOpen.measurableSet.union (hS_cnt.mono Set.inter_subset_right).measurableSet

theorem measurable_of_switch (E : ℝ → Prop) (Z : Finset ℝ)
    (hZ : ∀ ρ ρ' : ℝ, ρ ≤ ρ' → (∀ z ∈ Z, ∀ m : ℤ, ¬ (ρ ≤ z + (m : ℝ) ∧ z + (m : ℝ) ≤ ρ')) →
      (E ρ ↔ E ρ')) :
    Measurable E := by
  intro s _
  have h1 : MeasurableSet (E ⁻¹' {True}) := by
    have : E ⁻¹' {True} = {ρ : ℝ | E ρ} := by ext x; simp
    rw [this]; exact measurableSet_of_switch E Z hZ
  have h2 : MeasurableSet (E ⁻¹' {False}) := by
    have : E ⁻¹' {False} = {ρ : ℝ | E ρ}ᶜ := by ext x; simp
    rw [this]; exact (measurableSet_of_switch E Z hZ).compl
  by_cases hT : True ∈ s <;> by_cases hF : False ∈ s
  · have : E ⁻¹' s = Set.univ := by
      ext x; simp only [Set.mem_preimage, Set.mem_univ, iff_true]
      by_cases hx : E x
      · rwa [eq_true hx]
      · rwa [eq_false hx]
    rw [this]; exact MeasurableSet.univ
  · have : E ⁻¹' s = E ⁻¹' {True} := by
      ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff]
      by_cases hx : E x
      · simp [eq_true hx, hT]
      · simp [eq_false hx, hF]
    rw [this]; exact h1
  · have : E ⁻¹' s = E ⁻¹' {False} := by
      ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff]
      by_cases hx : E x
      · simp [eq_true hx, hT]
      · simp [eq_false hx, hF]
    rw [this]; exact h2
  · have : E ⁻¹' s = ∅ := by
      ext x; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      by_cases hx : E x
      · rwa [eq_true hx]
      · rwa [eq_false hx]
    rw [this]; exact MeasurableSet.empty

end

end KcShift95.Signed
