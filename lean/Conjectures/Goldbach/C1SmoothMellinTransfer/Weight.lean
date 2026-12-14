import Mathlib
import Conjectures.Goldbach.C1SmoothMellinTransfer.Stage

open Finset Filter Topology MeasureTheory Real
open ArithmeticFunction hiding log
open scoped ArithmeticFunction
open scoped Classical
noncomputable section
namespace SmoothCOne

variable {N m q : ℕ} {w : ℝ → ℝ} {H T : ℝ}


def wt (N m : ℕ) (w : ℝ → ℝ) (n : ℕ) := Λ n * U m w ((n:ℝ)/N)
def tw (m : ℕ) (w : ℝ → ℝ) (L : ℝ) (n : ℕ) := Λ n * tri m w L (log n)

def pweight (n : ℕ) := 1 / (n:ℝ)^((201:ℝ)/200)

lemma pweight_sum : Summable pweight :=
  Real.summable_one_div_nat_rpow.mpr (by norm_num)
lemma pweight_nn (n : ℕ) : 0 ≤ pweight n := by unfold pweight;positivity
lemma pweight_exp {n : ℕ} (hn : 0 < n) :
    pweight n = exp (-(201/200)*log n) := by
  rw [pweight,Real.rpow_def_of_pos (by positivity),one_div,← Real.exp_neg]
  ring_nf

lemma wt_zero (N m : ℕ) (w : ℝ → ℝ) : wt N m w 0 = 0 := by simp [wt]
lemma tw_zero (m : ℕ) (w : ℝ → ℝ) (L : ℝ) : tw m w L 0 = 0 := by simp [tw]

lemma Stage.wt_log (s : Stage w N m H T) {n : ℕ} (hn : 0 < n) :
    wt N m w n = Λ n * ulog m w (log n-H^200) := by
  have hp := s.nr
  rw [wt,← Real.exp_log (by positivity : 0 < (n:ℝ)/N),Real.log_div
    (by positivity) hp.ne',s.logN,U_exp]

lemma Stage.wt_nn (s : Stage w N m H T) (n : ℕ) : 0 ≤ wt N m w n := by
  rcases n.eq_zero_or_pos with rfl|hn
  · exact (wt_zero ..).ge
  rw [s.wt_log hn]
  exact mul_nonneg vonMangoldt_nonneg (s.ulog_nn _)

lemma Stage.wt_le (s : Stage w N m H T) (n : ℕ) :
    wt N m w n ≤ log (n:ℝ)*H^19 := by
  have hp := s.pos
  have hn := s.nr
  rcases n.eq_zero_or_pos with rfl|hn'
  · rw [wt_zero];exact mul_nonneg (Real.log_natCast_nonneg _) (by positivity)
  rw [s.wt_log hn']
  exact mul_le_mul vonMangoldt_le_log (s.ulog_bd _) (s.ulog_nn _) (Real.log_natCast_nonneg _)

lemma Stage.tw_eq (s : Stage w N m H T) (n : ℕ) :
    tw m w (H^200) n = cut (log n/H^200) * wt N m w n := by
  rcases n.eq_zero_or_pos with rfl|hn
  · rw [wt_zero,tw_zero,mul_zero]
  rw [tw,tri,s.wt_log hn,mul_left_comm]

lemma Stage.tw_nn (s : Stage w N m H T) (n : ℕ) : 0 ≤ tw m w (H^200) n := by
  rw [s.tw_eq];exact mul_nonneg (cut_nn _) (s.wt_nn _)

lemma Stage.tw_le (s : Stage w N m H T) (n : ℕ) : tw m w (H^200) n ≤ wt N m w n := by
  rw [s.tw_eq];exact mul_le_of_le_one_left (s.wt_nn _) (cut_le _)

lemma tw_log {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : tw m w L n ≠ 0) :
    log (n:ℝ) ≤ 1025*L := by
  by_contra! hh
  exact hn (by rw [tw,tri,cut_out (Or.inr ((le_div_iff₀ hL).mpr hh.le)),zero_mul,mul_zero])

lemma tw_summable (m : ℕ) (w : ℝ → ℝ) {L : ℝ} (hL : 0 < L) : Summable (tw m w L) := by
  apply summable_of_ne_finset_zero (s:=range (⌊exp (1025*L)⌋₊ + 1))
  intro n hn
  by_contra hh
  have hp : 0 < n := Nat.pos_of_ne_zero (by intro e;rw [e,tw_zero] at hh;contradiction)
  exact hn (mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor
    ((Real.log_le_iff_le_exp (by positivity)).mp (tw_log hL hh)))))

set_option maxRecDepth 4096 in
lemma Stage.far (s : Stage w N m H T) {n : ℕ} (hn : 0 < n)
    (hi : 1024*H^200 ≤ log (n:ℝ)) : wt N m w n ≤ H^20*pweight n := by
  have hp := s.pos
  have hl := s.logP
  have ha : Λ n ≤ H*exp (log n/1000) := by
    refine vonMangoldt_le_log.trans (LE.le.trans ?_ (mul_le_mul_of_nonneg_right
      (show 1000 ≤ H from le_trans (by norm_num) s.huge) (exp_pos _).le))
    linarith only [Real.add_one_le_exp (log n/1000)]
  have hx : 0 ≤ log (n:ℝ)-H^200 := by linarith
  rw [s.wt_log hn,pweight_exp hn]
  refine (mul_le_mul ha (s.ulog_tail hx) (s.ulog_nn _) (by positivity)).trans ?_
  rw [mul_mul_mul_comm,← Real.exp_add,show H*H^19=H^20 by ring]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

end SmoothCOne
