import Mathlib
import Conjectures.Goldbach.AgocImagZnegTwentysixAllplaneIrreducibleConjecture.Drops104
import Conjectures.Goldbach.AgocImagZnegTwentysixAllplaneIrreducibleConjecture.MassBound104

open Finset Filter Topology
noncomputable section
namespace Disc104.Fine

open NumberField Mine41 Real FineCert
open scoped Classical nonZeroDivisors

variable {B L M : ℝ} {p I J : Idl} {j : ℕ}

variable {z x : R} {a : Bool} {C : Cl}

def anchor (z : R) (a : Bool) : R := if a then 0 else z

theorem size_rank (hl : 0 < L) (hi : Rich L I) (hr : rankOf L I = j) :
    250 * ell I ≤ ((billed j:ℝ)+1)*L := by
  unfold billed
  rcases le_total 1324 (j+4) with he|he
  · rw [min_eq_left he]
    push_cast
    linarith only [hi.2]
  rw [min_eq_right he,← hr]
  push_cast
  linarith only [hi.log_le hl]

namespace Stage
variable (S : Stage z B)

def sector (L : ℝ) (a : Bool) (j : ℕ) (C : Cl) :=
  (pile a L j C).biUnion (fun I => S.guarded L I (anchor z a) (billed j))

def row (L : ℝ) (a : Bool) (j : ℕ) := (neutral a).biUnion (S.sector L a j)

def bad (L : ℝ) (a : Bool) := (Ico (start a) 1326).biUnion (S.row L a)

theorem sector_bound (h : S.Sound L) (hj : j ∈ Ico (start a) 1326) (C : Cl) :
    ((S.sector L a j C).card:ℝ) ≤ S.target L * (massSum a L j C * feeR (billed j)) := by
  have ht : ((S.sector L a j C).card:ℝ) ≤
      ∑ I ∈ pile a L j C, ((S.guarded L I (anchor z a) (billed j)).card:ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr card_biUnion_le
  apply ht.trans
  rw [massSum,sum_mul,mul_sum]
  refine sum_le_sum fun I hI => ?_
  obtain ⟨hi,hr,_⟩ := mem_pile.mp hI
  exact S.guard_bound h hi.rich _
    (billed_range ((start_range a).1.trans (mem_Ico.mp hj).1))
    (size_rank (by linarith [h.fit.window.1]) hi.rich hr)

theorem row_bound (h : S.Sound L) (h6 : Six) (hsp : Sparse L) (hsq : NoSquares L)
    (hj : j ∈ Ico (start a) 1326) :
    ((S.row L a j).card:ℝ) ≤ S.target L * (hs a * doneR a j * feeR (billed j)) := by
  have ht : ((S.row L a j).card:ℝ) ≤
      ∑ C ∈ neutral a, ((S.sector L a j C).card:ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr card_biUnion_le
  have hh (C) (hc : C ∈ neutral a) : ((S.sector L a j C).card:ℝ) ≤
      S.target L * (doneR a j * feeR (billed j)) :=
    (S.sector_bound h hj C).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hsp.inside h6 hsq hj hc) (fee_nonneg _))
      (S.target_pos h.fit).le)
  apply (ht.trans (sum_le_sum hh)).trans_eq
  rw [sum_const,neutral_card,nsmul_eq_mul,hs]
  ring

theorem bad_bound (h : S.Sound L) (h6 : Six) (hsp : Sparse L) (hsq : NoSquares L) (a : Bool) :
    ((S.bad L a).card:ℝ) ≤ S.target L * allowance a := by
  have ht : ((S.bad L a).card:ℝ) ≤
      ∑ j ∈ Ico (start a) 1326, ((S.row L a j).card:ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr card_biUnion_le
  have hu := ht.trans (sum_le_sum (fun _ hj => S.row_bound h h6 hsp hsq hj))
  rw [← mul_sum] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left (final_sum a) (S.target_pos h.fit).le)

theorem covered (hl : 0 < L) (hx : x ∈ S.simple L 1325) (hi : Good a L I)
    (hn : I ≠ 1) (hc : cl I ∈ neutral a) (he : red I x = red I (anchor z a)) :
    x ∈ S.bad L a := by
  have ht := hi.rich.rank_le hl
  exact mem_biUnion.mpr ⟨rankOf L I,mem_Ico.mpr ⟨hi.rank_ge hl hn,by omega⟩,
    mem_biUnion.mpr ⟨cl I,hc,mem_biUnion.mpr ⟨I,mem_pile.mpr ⟨hi,rfl,rfl⟩,
      S.into_guard hx (by unfold billed;omega) he⟩⟩⟩

theorem exists_good (h : S.Sound L) (h6 : Six) (hsp : Sparse L) (hsq : NoSquares L)
    (he : 9974/10000 * S.target L ≤ S.remaining L L) :
    ∃ x ∈ S.simple L 1325, x ∉ S.bad L true ∧ x ∉ S.bad L false := by
  have hx : ((S.bad L true ∪ S.bad L false).card:ℝ) ≤
      ((S.bad L true).card:ℝ) + (S.bad L false).card := by
    exact_mod_cast card_union_le (S.bad L true) (S.bad L false)
  have ha := S.bad_bound h h6 hsp hsq true
  have hb := S.bad_bound h h6 hsp hsq false
  norm_num [allowance] at ha hb
  have hh : ((S.bad L true ∪ S.bad L false).card:ℝ) < (S.simple L 1325).card := by
    linarith only [hx,ha,hb,S.simple_lower h he,S.target_pos h.fit]
  obtain ⟨x,hx,hn⟩ := exists_mem_notMem_of_card_lt_card (Nat.cast_lt.mp hh)
  exact ⟨x,hx,not_or.mp (mt mem_union.mpr hn)⟩

end Stage

end Disc104.Fine
end
