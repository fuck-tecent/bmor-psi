import Mathlib
import Conjectures.Goldbach.C1SmoothMellinTransfer.ByLevel

open Finset Filter Topology MeasureTheory Real
open ArithmeticFunction hiding log
open scoped ArithmeticFunction
open scoped Classical
noncomputable section
namespace SmoothCOne

variable {N m q : ℕ} {w : ℝ → ℝ} {H T : ℝ}


def leading (N q : ℕ) := if q = 1 then (N:ℝ) else 0
def omitSize (N : ℕ) (R : ℝ) (q : ℕ) := if R < (N:ℝ)/(q:ℝ) then (q:ℝ) else 0
def Rare (N : ℕ) (R H : ℝ) := (∑ q ∈ N.divisors, omitSize N R q) ≤ (N:ℝ)/H^980

lemma omit_nn (N q : ℕ) (R : ℝ) : 0 ≤ omitSize N R q := by rw [omitSize];split <;> positivity

lemma leading_sum (N : ℕ) [NeZero N] :
    ∑ q ∈ N.divisors, leading N q = (N:ℝ) := by
  rw [Finset.sum_eq_single_of_mem 1 (Nat.mem_divisors.mpr ⟨one_dvd _,NeZero.ne _⟩)]
  · simp [leading]
  · intro q _ h;rw [leading,ite_eq_right h]

variable [NeZero N]

lemma Stage.level_error (s : Stage w N m H T) (hr : Hyp) (r : Rich H)
    (R : ℝ) (hd : q ∈ N.divisors) :
    |leading N q + partRow N m w T R q - actualRow N m w H q| ≤
      (leading N q + (q.totient:ℝ))*(1/H^3000) + omitSize N R q*H^446 := by
  have hp := s.pos
  have hq := Nat.pos_of_mem_divisors hd
  have hj := (Nat.mem_divisors.mp hd).1
  let : NeZero q := ⟨hq.ne'⟩
  rw [partRow_eq,leading]
  rcases eq_or_ne q 1 with he | he
  · subst q
    rw [ite_eq_left rfl,ite_eq_right (by simp : ¬(1 < (1:ℕ) ∧ (N:ℝ)/(↑(1:ℕ)) ≤ R))]
    rw [add_zero,abs_sub_comm,add_mul]
    exact (s.major hr r).trans ((le_add_of_nonneg_right (by positivity)).trans
      (le_add_of_nonneg_right (mul_nonneg (omit_nn ..) (by positivity))))
  have h1 : 1 < q := by omega
  rw [ite_eq_right he,zero_add,zero_add]
  have hh := s.minor hr r hj h1
  by_cases hx : (N:ℝ)/q ≤ R
  · rw [ite_eq_left ⟨h1,hx⟩,abs_sub_comm]
    exact hh.trans (le_add_of_nonneg_right (mul_nonneg (omit_nn ..) (by positivity)))
  · rw [ite_eq_right (mt And.right hx),zero_sub,abs_neg,omitSize,ite_eq_left (not_le.mp hx)]
    have ha := abs_add_le (actualRow N m w H q - zrow N m w T q) (zrow N m w T q)
    rw [sub_add_cancel] at ha
    exact ha.trans (add_le_add hh (s.zrow_le hr hj))

lemma Stage.total_error (s : Stage w N m H T) (hr : Hyp) (r : Rich H)
    {R : ℝ} (hd : Rare N R H) :
    |1 + rows N m w T R - (N.totient:ℝ)/(N:ℝ)^2*S N m w| ≤ 1/H^500 := by
  have hp := s.pos
  have hn := s.nr
  conv_lhs => rw [s.row_sum,rows,← div_self hn.ne',← add_div,← sub_div,abs_div,abs_of_pos hn]
  have h1 : |(N:ℝ) + (∑ q ∈ N.divisors, partRow N m w T R q) -
      (∑ q ∈ N.divisors, actualRow N m w H q)| ≤
        ((N:ℝ)+N)*(1/H^3000)+((N:ℝ)/H^980)*H^446 := by
    have hi := Finset.sum_le_sum (fun q hq => s.level_error hr r R hq)
    have h := (Finset.abs_sum_le_sum_abs _ _).trans hi
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,leading_sum,
      Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_add_distrib,
      leading_sum,← Nat.cast_sum,Nat.sum_totient,← Finset.sum_mul] at h
    exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hd (by positivity)))
  refine (div_le_div_of_nonneg_right h1 hn.le).trans ?_
  rw [show ((↑N+N)*(1/H^3000)+((N:ℝ)/H^980)*H^446)/N =
    1/H^3000+1/H^3000+1/H^534 by field_simp]
  exact (add_le_add (s.invsum (k:=2000) (by decide) (by decide)) le_rfl).trans
    (s.invsum (i:=2000) (j:=534) (k:=500) (by decide) (by decide))

end SmoothCOne
