import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.GridPack

/-! Exact decoding of the four slices and an upper rounding for every fee. -/

noncomputable section
namespace PM.Grid.Box
open Finset

private theorem round_part (y F dy : ℕ) (hy : 0 < y) :
    ((dy:ℝ)/M + 1/10^10) * ((F:ℝ)/M) *
        (2005*((F:ℝ)/M) + 9*((y:ℝ)/M)) / (2000*((y:ℝ)/M)^4) ≤
      ((((Q*M*(dy+3072)*F*(2005*F+9*y))/(2000*y^4)+1 : ℕ) : ℝ) / Q) := by
  let n := Q*M*(dy+3072)*F*(2005*F+9*y)
  let d := 2000*y^4
  have hM : 0 < (M:ℝ) := by norm_num [M,K]
  have hQ : 0 < (Q:ℝ) := by norm_num [Q]
  have hd : 0 < d := by unfold d; positivity
  have hround : (n:ℝ) / d ≤ ((n / d + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < d), mul_comm]
    exact_mod_cast (Nat.lt_mul_div_succ n hd).le
  refine le_trans (b := (n:ℝ) / d / Q) ?_ (div_le_div_of_nonneg_right hround hQ.le)
  apply le_of_eq
  have hstep : (1:ℝ)/10^10 = 3072 / M := by norm_num [M, K]
  rw [hstep]
  unfold n d
  push_cast
  field_simp

theorem fee_upper {b : Box} (hb : b.check = true) :
    b.cell.fee ≤ (b.fee:ℝ)/Q := by
  have hh := hh_eq hb
  have hd := hd_eq hb
  have hM : 0 < (M:ℝ) := by norm_num [M,K]
  have hQ : 0 < (Q:ℝ) := by norm_num [Q]
  simp only [check,Bool.and_eq_true] at hb
  obtain ⟨⟨h₁,_⟩,h₂⟩ := hb
  unfold basic at h₁
  unfold tidy at h₂
  obtain ⟨_,_,hS,hst,_⟩ := of_decide_eq_true h₁
  obtain ⟨_,hl,hh',hdy⟩ := of_decide_eq_true h₂
  have hS' : b.S < 246895*K := hS.trans_lt (by norm_num [K])
  have hlo : b.cell.low = (b.low:ℝ)/M := by
    have hlr : (3:ℝ)*b.low = 2*↑(246895*K - b.S : ℕ) := by exact_mod_cast hl
    rw [Nat.cast_sub hS'.le] at hlr
    change 2*(0.246895-(b.S:ℝ)/M)/3 = _
    norm_num [M, K] at hlr ⊢
    linarith only [hlr]
  have hhi : b.cell.high = (b.high:ℝ)/M := by
    have hhr : (4:ℝ)*b.high = min (↑(360000*K : ℕ)) (b.d:ℝ) := by exact_mod_cast hh'
    rw [Cell.high, hd, show (0.09:ℝ) = ((↑(360000*K:ℕ):ℝ)/M)/4 by norm_num [M,K],
      min_div_div_right (by norm_num : (0:ℝ) ≤ 4), min_div_div_right hM.le, ← hhr]
    ring
  rw [Cell.fee]
  split
  · rename_i h
    have ht : b.t < b.h := by
      have ht := h.1
      rw [hh] at ht
      change (b.t:ℝ)/M < (b.h:ℝ)/M at ht
      exact_mod_cast (div_lt_div_iff_of_pos_right hM).mp ht
    have hle : b.low ≤ b.high := by
      have ht := h.2
      rw [hlo,hhi] at ht
      exact_mod_cast (div_le_div_iff_of_pos_right hM).mp ht
    have hstep : b.cell.dy = (b.dy:ℝ)/M := by
      have hsym : (4:ℝ)*b.dy = ↑(b.high - b.low : ℕ) := by exact_mod_cast hdy
      rw [Nat.cast_sub hle] at hsym
      rw [Cell.dy,hlo,hhi,← sub_div,← hsym]
      ring
    have hpart (i : ℕ) (hi : i ∈ range 4) : b.cell.part i ≤ (b.part i : ℝ) / Q := by
      have hi' := Nat.mul_le_mul_right b.dy (mem_range.mp hi).le
      have hyle : b.y i ≤ b.high := by
        rw [y]
        exact (Nat.add_le_add_left (hi'.trans_eq hdy) _).trans_eq (Nat.add_sub_of_le hle)
      have hyp : 0 < b.y i := by
        have hhpos := Nat.mul_pos (by decide : 0 < 2) (Nat.sub_pos_of_lt hS')
        rw [← hl] at hhpos
        exact (Nat.pos_of_mul_pos_left hhpos).trans_le (Nat.le_add_right _ _)
      have hy : b.cell.y i = (b.y i:ℝ)/M := by
        rw [Cell.y,hlo,hstep,y]
        push_cast
        ring
      have hf : b.cell.F i = (b.F i:ℝ)/M := by
        have hdt : 4 * b.y i ≤ b.d := (Nat.mul_le_mul_left _ hyle).trans
          (hh'.trans_le (min_le_right _ _))
        rw [Cell.F,hy,hh,hd,F,Nat.cast_add,Nat.cast_min,Nat.cast_sub (hst.trans ht.le),
          Nat.cast_sub hdt,Nat.cast_mul, show b.cell.s = (b.s:ℝ)/M from rfl,
          show (1:ℝ)/10^10 = 3072 / M by norm_num [M,K]]
        push_cast
        rw [mul_div_assoc', ← sub_div, ← sub_div, min_div_div_right hM.le, add_div]
      rw [Cell.part,hf,hy,hstep]
      exact round_part _ _ _ hyp
    refine (sum_le_sum hpart).trans_eq ?_
    rw [fee, ite_eq_left ⟨ht,hle⟩]
    simp only [sum_range_succ,sum_range_zero,zero_add,Nat.cast_add,add_div]
  · positivity

end PM.Grid.Box
end
