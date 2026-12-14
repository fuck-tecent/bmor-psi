import Mathlib
import Conjectures.Goldbach.ChowlaHadicMomentTransfer
namespace KcShift95.Signed
open ChowlaMT Classical
theorem G13_F2_close' (a b : ℝ) (hb : 0 < b) (hab : |a| ≤ b) (w : ℤ × ℤ) (W : ℝ)
    (hw1 : |(w.1 : ℝ)| ≤ W) (hw2 : |(w.2 : ℝ)| ≤ W)
    (N : ℕ) (hN : (0 : ℝ) < N) (i : ℕ × ℕ × ℕ) (hi1 : i.1 < N) (hi2 : i.2.1 < N)
    (hi3 : i.2.2 < N) (q : ℝ × ℝ × ℝ) (hq : q ∈ cellBox N i) :
    |(q.2.1 * ((w.1 : ℝ) + q.2.2 * (w.2 : ℝ)) - (a / (b * q.1)) * (w.2 : ℝ)) -
      ((1 + (i.2.1 : ℝ) / N) * ((w.1 : ℝ) + ((i.2.2 : ℝ) / N) * (w.2 : ℝ)) -
        (a / (b * (1 + 15 * (i.1 : ℝ) / N))) * (w.2 : ℝ))| ≤ 46 * W / N := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
    G13_cell_bounds N hN i hi1 hi2 hi3 q hq
  have hW : 0 ≤ W := le_trans (abs_nonneg _) hw1
  set s0 := 1 + 15 * (i.1 : ℝ) / N with hs0
  set t0 := 1 + (i.2.1 : ℝ) / N with ht0
  set r0 := (i.2.2 : ℝ) / N with hr0
  have hl : |(w.1 : ℝ) + q.2.2 * (w.2 : ℝ)| ≤ 2 * W := by
    calc |(w.1 : ℝ) + q.2.2 * (w.2 : ℝ)| ≤ |(w.1 : ℝ)| + |q.2.2| * |(w.2 : ℝ)| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ W + 1 * W := by
          gcongr
          rw [abs_of_nonneg (by linarith)]; exact h13
      _ = 2 * W := by ring
  have hdt : |q.2.1 - t0| ≤ 1 / N := by rw [abs_of_nonneg (by linarith)]; linarith
  have hdr : |q.2.2 - r0| ≤ 1 / N := by rw [abs_of_nonneg (by linarith)]; linarith
  have ht0' : |t0| ≤ 2 := by rw [abs_of_nonneg (by linarith)]; linarith
  have hK : |a / b| ≤ 1 := by
    rw [abs_div, abs_of_pos hb]; exact div_le_one_of_le₀ hab hb.le
  have hq1pos : 0 < q.1 := by linarith
  have hs0pos : 0 < s0 := by linarith
  have hinv : |1 / q.1 - 1 / s0| ≤ 15 / N := by
    rw [div_sub_div _ _ hq1pos.ne' hs0pos.ne', abs_div, abs_of_pos (mul_pos hq1pos hs0pos),
      div_le_iff₀ (mul_pos hq1pos hs0pos)]
    have hh : |1 * s0 - q.1 * 1| ≤ 15 / N := by
      rw [abs_le]; constructor <;> linarith
    have h1le : 1 ≤ q.1 * s0 := by nlinarith
    calc |1 * s0 - q.1 * 1| ≤ 15 / N := hh
      _ = 15 / N * 1 := by ring
      _ ≤ 15 / N * (q.1 * s0) := by gcongr
  clear_value s0 t0 r0
  have key : (q.2.1 * ((w.1 : ℝ) + q.2.2 * (w.2 : ℝ)) - (a / (b * q.1)) * (w.2 : ℝ)) -
      (t0 * ((w.1 : ℝ) + r0 * (w.2 : ℝ)) - (a / (b * s0)) * (w.2 : ℝ)) =
      ((q.2.1 - t0) * ((w.1 : ℝ) + q.2.2 * (w.2 : ℝ)) + t0 * ((q.2.2 - r0) * (w.2 : ℝ))) -
        (a / b) * ((1 / q.1 - 1 / s0) * (w.2 : ℝ)) := by ring
  rw [key]
  calc _ ≤ |(q.2.1 - t0) * ((w.1 : ℝ) + q.2.2 * (w.2 : ℝ)) + t0 * ((q.2.2 - r0) * (w.2 : ℝ))| +
        |(a / b) * ((1 / q.1 - 1 / s0) * (w.2 : ℝ))| := abs_sub _ _
    _ ≤ (|(q.2.1 - t0) * ((w.1 : ℝ) + q.2.2 * (w.2 : ℝ))| + |t0 * ((q.2.2 - r0) * (w.2 : ℝ))|) +
        |(a / b) * ((1 / q.1 - 1 / s0) * (w.2 : ℝ))| := by gcongr; exact abs_add_le _ _
    _ = (|q.2.1 - t0| * |(w.1 : ℝ) + q.2.2 * (w.2 : ℝ)| + |t0| * (|q.2.2 - r0| * |(w.2 : ℝ)|)) +
        |a / b| * (|1 / q.1 - 1 / s0| * |(w.2 : ℝ)|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul]
    _ ≤ (1 / N * (2 * W) + 2 * (1 / N * W)) + 1 * (15 / N * W) := by gcongr
    _ = 19 * W / N := by ring
    _ ≤ 46 * W / N := by gcongr; norm_num

theorem G13_mem' (a b : ℝ) (hb : 0 < b) (hab : |a| ≤ b) (w : ℤ × ℤ) (W : ℝ)
    (hw1 : |(w.1 : ℝ)| ≤ W) (hw2 : |(w.2 : ℝ)| ≤ W) (N : ℕ) (hN : 32 * W + 32 ≤ (N : ℝ))
    (i : ℕ × ℕ × ℕ) (hi : i ∈ mixedCells N (boxSet a b w)) :
    i ∈ (G13_U1 N w (46 * W / N) 1 ∪ G13_U1 N w (46 * W / N) 16) ∪
      (G13_U2 N a b w (46 * W / N) 1 ∪ G13_U2 N a b w (46 * W / N) 2) := by
  have hW : 0 ≤ W := le_trans (abs_nonneg _) hw1
  have hNpos : (0 : ℝ) < N := by linarith
  unfold mixedCells at hi
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_range,
    Finset.mem_range, Finset.mem_range] at hi
  obtain ⟨⟨hi1, hi2, hi3⟩, ⟨q1, hq1c, hq1b⟩, ⟨q2, hq2c, hq2b⟩⟩ := hi
  have c11 := G13_F1_close w W hw1 hw2 N hNpos i hi1 hi2 hi3 q1 hq1c
  have c12 := G13_F1_close w W hw1 hw2 N hNpos i hi1 hi2 hi3 q2 hq2c
  have c21 := G13_F2_close' a b hb hab w W hw1 hw2 N hNpos i hi1 hi2 hi3 q1 hq1c
  have c22 := G13_F2_close' a b hb hab w W hw1 hw2 N hNpos i hi1 hi2 hi3 q2 hq2c
  have hl0 := G13_l0_ge a b w W hw2 N hN i hi1 hi2 hi3 q1 hq1c hq1b
  have mem1 : ∀ β : ℝ, |(1 + 15 * (i.1 : ℝ) / N) * ((w.1 : ℝ) + ((i.2.2 : ℝ) / N) * (w.2 : ℝ)) - β|
      ≤ 46 * W / N → i ∈ G13_U1 N w (46 * W / N) β := by
    intro β hβ
    unfold G13_U1
    rw [Finset.mem_biUnion]
    refine ⟨(i.2.1, i.2.2), ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨⟨hi2, hi3⟩, hl0⟩
    · rw [Finset.mem_image]
      refine ⟨i.1, ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨hi1, hβ⟩
  have mem2 : ∀ β : ℝ, |(1 + (i.2.1 : ℝ) / N) * ((w.1 : ℝ) + ((i.2.2 : ℝ) / N) * (w.2 : ℝ)) -
        (a / (b * (1 + 15 * (i.1 : ℝ) / N))) * (w.2 : ℝ) - β|
      ≤ 46 * W / N → i ∈ G13_U2 N a b w (46 * W / N) β := by
    intro β hβ
    unfold G13_U2
    rw [Finset.mem_biUnion]
    refine ⟨(i.1, i.2.2), ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨⟨hi1, hi3⟩, hl0⟩
    · rw [Finset.mem_image]
      refine ⟨i.2.1, ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨hi2, hβ⟩
  simp only [boxSet, Set.mem_ofPred_eq] at hq1b hq2b
  obtain ⟨b1, b2, b3, b4⟩ := hq1b
  have a11 := abs_le.mp c11
  have a12 := abs_le.mp c12
  have a21 := abs_le.mp c21
  have a22 := abs_le.mp c22
  rw [not_and_or, not_and_or, not_and_or] at hq2b
  rcases hq2b with e | e | e | e
  · rw [not_le] at e
    refine Finset.mem_union_left _ (Finset.mem_union_left _ (mem1 1 ?_))
    rw [abs_le]; constructor <;> linarith
  · rw [not_le] at e
    refine Finset.mem_union_left _ (Finset.mem_union_right _ (mem1 16 ?_))
    rw [abs_le]; constructor <;> linarith
  · rw [not_le] at e
    refine Finset.mem_union_right _ (Finset.mem_union_left _ (mem2 1 ?_))
    rw [abs_le]; constructor <;> linarith
  · rw [not_le] at e
    refine Finset.mem_union_right _ (Finset.mem_union_right _ (mem2 2 ?_))
    rw [abs_le]; constructor <;> linarith

theorem mixed_boxSet_le' (a b : ℝ) (hb : 0 < b) (hab : |a| ≤ b) (w : ℤ × ℤ) (W : ℝ)
    (hw1 : |(w.1 : ℝ)| ≤ W) (hw2 : |(w.2 : ℝ)| ≤ W) (N : ℕ) (hN : 32 * W + 32 ≤ (N : ℝ)) :
    ((mixedCells N (boxSet a b w)).card : ℝ) ≤ (N : ℝ) ^ 2 * (10000 * (W + 1)) := by
  have hW : 0 ≤ W := le_trans (abs_nonneg _) hw1
  have hNpos : (0 : ℝ) < N := by linarith
  have hsub : mixedCells N (boxSet a b w) ⊆
      (G13_U1 N w (46 * W / N) 1 ∪ G13_U1 N w (46 * W / N) 16) ∪
        (G13_U2 N a b w (46 * W / N) 1 ∪ G13_U2 N a b w (46 * W / N) 2) :=
    fun i hi => G13_mem' a b hb hab w W hw1 hw2 N hN i hi
  have hc := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)))
  have hcR : ((mixedCells N (boxSet a b w)).card : ℝ) ≤
      ((G13_U1 N w (46 * W / N) 1).card : ℝ) + ((G13_U1 N w (46 * W / N) 16).card : ℝ) +
        (((G13_U2 N a b w (46 * W / N) 1).card : ℝ) +
          ((G13_U2 N a b w (46 * W / N) 2).card : ℝ)) := by
    exact_mod_cast hc
  have u1 := G13_U1_card N w W 1 hW hNpos
  have u2 := G13_U1_card N w W 16 hW hNpos
  have u3 := G13_U2_card N a b w W 1 hW hNpos
  have u4 := G13_U2_card N a b w W 2 hW hNpos
  have hsq : 0 ≤ (N : ℝ) ^ 2 := sq_nonneg _
  nlinarith [mul_nonneg hsq hW]


end KcShift95.Signed
