import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.RowConv

namespace GBDiag.Row

noncomputable section
open Finset

variable {r N M W : ℕ}

theorem ind_support (N : ℕ) : ∀ x, x ∉ seg N → indH N x = 0 :=
  fun _ hx => ite_eq_right hx

theorem bal_support (w b m : ℕ) : ∀ x, x ∉ seg (H w m) → bal w b m x = 0 :=
  fun _ hx => ite_eq_right hx

theorem ind_energy_le (N r : ℕ) (hM : 1 ≤ M) :
    energy N M r (indH N) ≤ (3 : ℝ)^2 * N * (M : ℝ)^2 := by
  have hm : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hn : (seg N).card = N := by simp [seg, Int.card_Icc]
  have hy : (rad M).card = 2 * M + 1 := by
    simp only [rad, Int.card_Icc]
    omega
  calc
    _ ≤ ∑ _x ∈ seg N, ∑ _h ∈ rad M, ∑ _g ∈ rad M, (1 : ℝ) := by
      refine sum_le_sum fun x _ => sum_le_sum fun h _ => sum_le_sum fun g _ => ?_
      unfold quad indH
      split_ifs <;> norm_num
    _ = N * ((2 : ℝ) * M + 1)^2 := by simp [hn, hy, sq]; ring
    _ ≤ (N : ℝ) * ((3 : ℝ) * M)^2 := by
      gcongr
      linarith
    _ = _ := by ring

private theorem mod_single [Fact r.Prime] (hr : 2 < r) (hW : 0 < W) (hWr : W < r)
    (b c : ℕ) (t x : ℤ) :
    (((W : ℤ)*x + b) ≡ ((W : ℤ)*(t-x) + c) [ZMOD r]) ↔
      x ≡ (((residue r W b c + t) / 2).val : ℤ) [ZMOD r] := by
  have h2 : (2 : ZMod r) ≠ 0 := by
    simpa using (show ((2 : ℕ) : ZMod r) ≠ 0 from
      mt (ZMod.natCast_eq_zero_iff 2 r).mp (Nat.not_dvd_of_pos_of_lt (by decide) hr))
  rw [mod_iff hW hWr, ← ZMod.intCast_eq_intCast_iff, Int.cast_natCast,
    ZMod.natCast_zmod_val, eq_div_iff h2, Int.cast_sub]
  constructor
  · intro h
    linear_combination h
  · intro h
    linear_combination h

theorem delta_ind [Fact r.Prime] (hr : 2 < r) (hW : 0 < W) (hWr : W < r)
    (b c N : ℕ) (t : ℤ) :
    rowDelta W r b c N (indH N) (indH N) t =
      (r : ℝ) * (((Icc (max 1 (t-N)) (min (N:ℤ) (t-1))).filter fun x =>
        x ≡ (((residue r W b c + t) / 2).val : ℤ) [ZMOD r]).card : ℝ) -
        ((Icc (max 1 (t-N)) (min (N:ℤ) (t-1))).card : ℝ) := by
  have he : Icc (max 1 (t-N)) (min (N:ℤ) (t-1)) = (seg N).filter (fun x => t-x ∈ seg N) := by
    ext x
    simp only [mem_filter, seg, mem_Icc, max_le_iff, le_min_iff]
    omega
  rw [he]
  unfold rowDelta
  congr 1
  · congr 1
    rw [← sum_boole, sum_filter]
    refine sum_congr rfl fun x hx => ?_
    simp only [indH, hx, ite_true, one_mul, mod_single hr hW hWr]
    split_ifs <;> rfl
  · rw [← sum_boole]
    exact sum_congr rfl fun x hx => by simp [indH, hx]

theorem delta_add_sq (W r b c N : ℕ) (u v : ℤ → ℝ) (t : ℤ) :
    rowDelta W r b c N (u + indH N) (v + indH N) t ^ 2 ≤ 4 *
      (rowDelta W r b c N u v t ^ 2 + rowDelta W r b c N u (indH N) t ^ 2 +
        rowDelta W r b c N (indH N) v t ^ 2 + rowDelta W r b c N (indH N) (indH N) t ^ 2) := by
  have he : rowDelta W r b c N (u + indH N) (v + indH N) t =
      rowDelta W r b c N u v t + rowDelta W r b c N u (indH N) t +
        rowDelta W r b c N (indH N) v t + rowDelta W r b c N (indH N) (indH N) t := by
    have hite (P : Prop) [Decidable P] (a d : ℝ) :
        (if P then a + d else 0) = (if P then a else 0) + (if P then d else 0) := by
      split <;> simp
    simp only [rowDelta, Pi.add_apply, add_mul, mul_add, hite, sum_add_distrib]
    ring
  rw [he]
  generalize rowDelta W r b c N u v t = a₁
  generalize rowDelta W r b c N u (indH N) t = a₂
  generalize rowDelta W r b c N (indH N) v t = a₃
  generalize rowDelta W r b c N (indH N) (indH N) t = a₄
  nlinarith only [sq_nonneg (a₁ - a₂), sq_nonneg (a₃ - a₄), sq_nonneg (a₁ + a₂ - (a₃ + a₄))]

end

end GBDiag.Row
