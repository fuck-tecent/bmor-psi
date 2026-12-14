import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.Core

namespace GBDiag.Bessel
open Finset
open scoped BigOperators

private theorem sum_seg_eq_range (N : ℕ) (h : ℤ → ℝ) :
    (∑ s ∈ seg N, h s) = ∑ i ∈ range N, h ((i : ℤ) + 1) := by
  have hseg : seg N = (range N).image (fun i : ℕ => (i : ℤ) + 1) := by
    ext s
    simp only [seg, mem_Icc, mem_image, mem_range]
    constructor
    · intro hs
      exact ⟨(s - 1).toNat, by omega, by omega⟩
    · rintro ⟨i, _, rfl⟩
      omega
  rw [hseg, sum_image (fun i _ j _ hij => by omega)]

private theorem sum_range_sub_shift (N : ℕ) (g : ℕ → ℝ) :
    (∑ i ∈ range N, g i) - (∑ i ∈ range N, g (i + 1)) = g 0 - g N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ]
    linarith

private theorem sum_seg_shift_one (N : ℕ) {M : ℝ} (h : ℤ → ℝ) (hh : ∀ z, |h z| ≤ M) :
    |(∑ s ∈ seg N, h s) - (∑ s ∈ seg N, h (s + 1))| ≤ 2 * M := by
  rw [sum_seg_eq_range N h, sum_seg_eq_range N (fun s => h (s + 1))]
  have hcast : (∑ i ∈ range N, h (((i : ℤ) + 1) + 1)) =
      ∑ i ∈ range N, h (((i + 1 : ℕ) : ℤ) + 1) :=
    sum_congr rfl fun i _ => by push_cast; rfl
  rw [hcast, sum_range_sub_shift N (fun i : ℕ => h ((i : ℤ) + 1))]
  calc
    |h (((0 : ℕ) : ℤ) + 1) - h ((N : ℤ) + 1)|
      ≤ |h (((0 : ℕ) : ℤ) + 1)| + |h ((N : ℤ) + 1)| := abs_sub _ _
    _ ≤ M + M := add_le_add (hh _) (hh _)
    _ = 2 * M := by ring

private theorem sum_seg_shift_nat (N : ℕ) {M : ℝ} (hM : 0 ≤ M) (k : ℕ) (f : ℤ → ℝ)
    (hf : ∀ z, |f z| ≤ M) :
    |(∑ s ∈ seg N, f s) - (∑ s ∈ seg N, f (s + (k : ℤ)))| ≤ 2 * (k : ℝ) * M := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, add_zero, sub_self, abs_zero]
    exact mul_nonneg (by norm_num) hM
  | succ n ih =>
    have hsplit :
        (∑ s ∈ seg N, f s) - (∑ s ∈ seg N, f (s + ((n + 1 : ℕ) : ℤ))) =
          ((∑ s ∈ seg N, f s) - (∑ s ∈ seg N, f (s + (n : ℤ)))) +
          ((∑ s ∈ seg N, f (s + (n : ℤ))) - (∑ s ∈ seg N, f (s + 1 + (n : ℤ)))) := by
      have heq : (∑ s ∈ seg N, f (s + ((n + 1 : ℕ) : ℤ))) =
          ∑ s ∈ seg N, f (s + 1 + (n : ℤ)) :=
        sum_congr rfl fun s _ => by congr 1; push_cast; ring
      rw [heq]
      ring
    rw [hsplit]
    have hone := sum_seg_shift_one N (fun s => f (s + (n : ℤ))) (fun z => hf (z + (n : ℤ)))
    calc
      |((∑ s ∈ seg N, f s) - (∑ s ∈ seg N, f (s + (n : ℤ)))) +
          ((∑ s ∈ seg N, f (s + (n : ℤ))) - (∑ s ∈ seg N, f (s + 1 + (n : ℤ))))|
        ≤ |(∑ s ∈ seg N, f s) - (∑ s ∈ seg N, f (s + (n : ℤ)))| +
          |(∑ s ∈ seg N, f (s + (n : ℤ))) - (∑ s ∈ seg N, f (s + 1 + (n : ℤ)))| :=
        abs_add_le _ _
      _ ≤ 2 * (n : ℝ) * M + 2 * M := add_le_add ih hone
      _ = 2 * ((n + 1 : ℕ) : ℝ) * M := by push_cast; ring

theorem segment_shift {N : ℕ} {M : ℝ} (hN : 0 < N) (hM : 0 ≤ M) (x : ℤ) (f : ℤ → ℝ)
    (hf : ∀ z, |f z| ≤ M) :
    |(𝔼 s ∈ seg N, f s) - (𝔼 s ∈ seg N, f (s + x))| ≤ 2 * ((|x| : ℤ) : ℝ) * M / (N : ℝ) := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hcard : (seg N).card = N := by
    rw [seg, Int.card_Icc]
    omega
  simp only [expect_eq_sum_div_card, hcard]
  rw [← sub_div, abs_div, abs_of_pos hNr]
  refine div_le_div_of_nonneg_right ?_ hNr.le
  let k : ℕ := x.natAbs
  have hk : ((|x| : ℤ) : ℝ) = (k : ℝ) := by
    rw [← Int.natCast_natAbs x, Int.cast_natCast]
  rw [hk]
  rcases Int.natAbs_eq x with hxk | hxk
  · rw [hxk]
    exact sum_seg_shift_nat N hM k f hf
  · rw [hxk]
    let g : ℤ → ℝ := fun z => f (z - (k : ℤ))
    have hg : ∀ z, |g z| ≤ M := fun z => hf (z - (k : ℤ))
    have h1 : (∑ s ∈ seg N, f s) = ∑ s ∈ seg N, g (s + (k : ℤ)) :=
      sum_congr rfl fun s _ => by dsimp [g]; congr 1; ring
    have h2 : (∑ s ∈ seg N, f (s + -(k : ℤ))) = ∑ s ∈ seg N, g s :=
      sum_congr rfl fun s _ => by simp only [g, sub_eq_add_neg]
    rw [h1, h2, abs_sub_comm]
    exact sum_seg_shift_nat N hM k g hg

end GBDiag.Bessel
