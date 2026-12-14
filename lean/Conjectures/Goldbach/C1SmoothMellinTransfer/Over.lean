import Mathlib
import Conjectures.Goldbach.C1SmoothMellinTransfer.Weight

open Finset Filter Topology MeasureTheory Real
open ArithmeticFunction hiding log
open scoped ArithmeticFunction
open scoped Classical
noncomputable section
namespace SmoothCOne

variable {N m q : ℕ} {w : ℝ → ℝ} {H T : ℝ}


def blockW (S : Finset ℕ) (a : ℝ) (n : ℕ) := if n ∈ S then a else 0

lemma block_summable (S : Finset ℕ) (a : ℝ) : Summable (blockW S a) :=
  summable_of_ne_finset_zero fun n hn => by rw [blockW,ite_eq_right hn]
lemma block_sum (S : Finset ℕ) (a : ℝ) : ∑' n, blockW S a n = S.card * a := by
  rw [tsum_eq_sum (s:=S) (fun n hn => by rw [blockW,ite_eq_right hn])]
  refine (Finset.sum_congr rfl (g:=fun _ => a) (fun n hn => ?_)).trans ?_
  · rw [blockW,ite_eq_left hn]
  · rw [Finset.sum_const,nsmul_eq_mul]
lemma block_nn (S : Finset ℕ) {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : 0 ≤ blockW S a n := by
  rw [blockW];split <;> simp [ha]

def lowSet (L : ℝ) := range (⌊exp (L/8)⌋₊ + 1)
def excess (H : ℝ) (n : ℕ) := blockW (lowSet (H^200)) (H^219) n + H^20*pweight n

lemma excess_summable (H : ℝ) : Summable (excess H) :=
  (block_summable ..).add (pweight_sum.mul_left _)

lemma Big.excess_nn (b : Big H) (n : ℕ) : 0 ≤ excess H n := by
  have hp := b.pos
  exact add_nonneg (block_nn _ (by positivity) _) (mul_nonneg (by positivity) (pweight_nn _))

lemma lowSet_mem {n : ℕ} (hn : 0 < n) {L : ℝ} (h : log n ≤ L/8) : n ∈ lowSet L :=
  mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ((Real.log_le_iff_le_exp (by positivity)).mp h)))

lemma lowSet_card {L : ℝ} (hL : 0 < L) : ((lowSet L).card:ℝ) ≤ 2*exp (L/8) := by
  rw [lowSet,card_range,Nat.cast_add,Nat.cast_one]
  linarith [Nat.floor_le (exp_pos (L/8)).le,Real.one_le_exp_iff.mpr (by positivity : 0 ≤ L/8)]

set_option maxRecDepth 4096 in
lemma Stage.diff_excess (s : Stage w N m H T) (n : ℕ) :
    wt N m w n - tw m w (H^200) n ≤ excess H n := by
  have hp := s.pos
  have hL : 0 < H^200 := by positivity
  rcases n.eq_zero_or_pos with rfl|hn
  · rw [wt_zero,tw_zero,sub_zero];exact s.excess_nn _
  rcases le_total (log (n:ℝ)) (H^200/8) with h|h
  · rw [excess,blockW,ite_eq_left (lowSet_mem hn h)]
    refine (sub_le_self _ (s.tw_nn _)).trans ((s.wt_le _).trans ?_)
    apply le_add_of_le_of_nonneg _ (mul_nonneg (by positivity) (pweight_nn _))
    exact (mul_le_mul_of_nonneg_right (h.trans (by linarith : H^200/8 ≤ H^200))
      (by positivity : 0 ≤ H^19)).trans_eq (by ring)
  rcases le_total (1024*H^200) (log (n:ℝ)) with hh|hh
  · exact (sub_le_self _ (s.tw_nn _)).trans ((s.far hn hh).trans
      (le_add_of_nonneg_left (block_nn _ (by positivity) _)))
  · have hc := cut_one ((le_div_iff₀ hL).mpr (by linarith : 1/8*H^200 ≤ log n))
      ((div_le_iff₀ hL).mpr hh)
    rw [s.tw_eq,hc,one_mul,sub_self]
    exact s.excess_nn _

lemma Stage.wt_sum (s : Stage w N m H T) : Summable (wt N m w) := by
  have hp := s.pos
  exact Summable.of_nonneg_of_le s.wt_nn (fun n => (sub_le_iff_le_add.mp (s.diff_excess n)))
    ((excess_summable _).add (tw_summable m w (by positivity)))

end SmoothCOne
