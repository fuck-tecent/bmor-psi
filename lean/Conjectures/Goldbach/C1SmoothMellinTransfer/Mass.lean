import Mathlib
import Conjectures.Goldbach.C1SmoothMellinTransfer.Over
import Conjectures.Goldbach.C1SmoothMellinTransfer.BadSet

open Finset Filter Topology MeasureTheory Real
open ArithmeticFunction hiding log
open scoped ArithmeticFunction
open scoped Classical
noncomputable section
namespace SmoothCOne

variable {N m q : ℕ} {w : ℝ → ℝ} {H T : ℝ}


def Rich (H : ℝ) : Prop := (∑' n, pweight n) ≤ H

def cost (N : ℕ) (H : ℝ) (n : ℕ) :=
  excess H n + blockW (badSet N (H^200)) (H^220) n

lemma cost_sum (N : ℕ) (H : ℝ) : Summable (cost N H) :=
  (excess_summable _).add (block_summable _ _)

set_option maxRecDepth 4096 in
lemma Big.excess_estimate (b : Big H) (r : Rich H) :
    (∑' n, excess H n) ≤ exp (H^200/8)*H^221 := by
  have hp := b.pos
  have hl : 0 < H^200 := by positivity
  have h1 : 1 ≤ exp (H^200/8) := Real.one_le_exp_iff.mpr (by positivity)
  unfold excess
  rw [(block_summable ..).tsum_add (pweight_sum.mul_left _),block_sum,tsum_mul_left]
  have h2 : ((lowSet (H^200)).card:ℝ)*H^219 ≤ exp (H^200/8)*H^220 := by
    refine (mul_le_mul_of_nonneg_right (lowSet_card hl) (by positivity : 0 ≤ H^219)).trans ?_
    rw [mul_comm 2, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right b.two (by positivity)).trans_eq
      (by ring)) (by positivity)
  have h3 : H^20*(∑' n, pweight n) ≤ exp (H^200/8)*H^21 := by
    refine LE.le.trans ?_ (le_mul_of_one_le_left (by positivity) h1)
    exact (mul_le_mul_of_nonneg_left r (by positivity)).trans_eq (pow_succ H 20).symm
  refine (add_le_add h2 h3).trans ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (b.sum (by decide) (by decide)) (by positivity)

set_option maxRecDepth 4096 in
lemma Stage.cost_estimate (s : Stage w N m H T) (r : Rich H) :
    (∑' n, cost N H n) / rt (H^200) ≤ 1/H^9300 := by
  have hp := s.pos
  have h1 : 1 ≤ exp (H^200/8) := Real.one_le_exp_iff.mpr (by positivity)
  have h2 : ((badSet N (H^200)).card:ℝ) * H^220 ≤ exp (H^200/8)*H^621 := by
    refine LE.le.trans ?_ (le_mul_of_one_le_left (by positivity) h1)
    exact (mul_le_mul_of_nonneg_right s.bad_card (by positivity)).trans_eq (by ring)
  unfold cost
  rw [(excess_summable _).tsum_add (block_summable ..),block_sum,
    div_le_div_iff₀ (rt_pos _) (by positivity),one_mul]
  calc
    _ ≤ (exp (H^200/8)*H^221 + exp (H^200/8)*H^621)*H^9300 :=
        mul_le_mul_of_nonneg_right (add_le_add (s.excess_estimate r) h2) (by positivity)
    _ ≤ exp (H^200/8)*H^700*H^9300 := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (s.sum (by decide) (by decide)) (exp_pos _).le) (by positivity)
    _ = exp (H^200/8)*H^10000 := by rw [mul_assoc,← pow_add]
    _ ≤ exp (H^200/8)*exp (H^200/10000) := mul_le_mul_of_nonneg_left s.exp_large (exp_pos _).le
    _ ≤ _ := by rw [← Real.exp_add,rt,Real.exp_le_exp];linarith [s.logP]

set_option maxRecDepth 4096 in
lemma Stage.tw_size (s : Stage w N m H T) (n : ℕ) :
    tw m w (H^200) n ≤ H^220 := by
  have hp := s.pos
  by_cases hn : tw m w (H^200) n = 0
  · rw [hn];positivity
  have ht := tw_log (by positivity) hn
  calc
    _ ≤ log (n:ℝ)*H^19 := (s.tw_le n).trans (s.wt_le n)
    _ ≤ 1025*H^200*H^19 := mul_le_mul_of_nonneg_right ht (by positivity)
    _ ≤ H*H^200*H^19 := by gcongr;exact le_trans (by norm_num) s.huge
    _ = _ := by ring

end SmoothCOne
