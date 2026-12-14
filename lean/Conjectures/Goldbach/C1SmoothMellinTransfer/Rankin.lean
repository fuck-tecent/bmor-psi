import Mathlib
import Conjectures.Goldbach.C1SmoothMellinTransfer.Euler

open Finset Filter Topology MeasureTheory Real
open ArithmeticFunction hiding log
open scoped ArithmeticFunction
open scoped Classical
noncomputable section
namespace SmoothCOne

variable {N m q : ℕ} {w : ℝ → ℝ} {H T : ℝ}


lemma rank_step (hN : 0 < N) {a R : ℝ} (ha : 0 ≤ a)
    (hR : 0 < R) (hs : H^1000 ≤ R^a) (hp : 0 < H) {d : ℕ} (hd : d ∈ N.divisors) :
    omitSize N R d ≤ ((N:ℝ)/H^1000)*((↑(N/d):ℝ)^(a-1)) := by
  rw [omitSize]
  split_ifs with hx
  · have hd0 : 0 < (d:ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hd
    have h1 : 0 < (N:ℝ)/d := by positivity
    rw [Nat.cast_div (Nat.mem_divisors.mp hd).1 hd0.ne',Real.rpow_sub_one h1.ne']
    have hh := hs.trans (Real.rpow_le_rpow hR.le hx.le ha)
    refine LE.le.trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hh h1.le) (by positivity : 0 ≤ (N:ℝ)/H^1000))
    field_simp
  · positivity

lemma rare_rank (hN : 0 < N) (hp : 0 < H) {a R : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1/2)
    (hR : 0 < R) (hs : H^1000 ≤ R^a)
    (he : exp (4*∑ p ∈ N.primeFactors, (p:ℝ)^(a-1)) ≤ H^20) :
    Rare N R H := by
  have hi := Finset.sum_le_sum (fun d h => rank_step hN ha hR hs hp (d:=d) h)
  rw [← Finset.mul_sum,Nat.sum_div_divisors N (fun d => (d:ℝ)^(a-1))] at hi
  exact hi.trans ((mul_le_mul_of_nonneg_left ((euler_bound hN hb).trans he)
    (by positivity)).trans_eq (by field_simp))

def Kcut (l : ℝ) := exp (10*l^2/log l)
def shift (l : ℝ) := log l/(2*l)
def scaleH (l : ℝ) := exp (l/200)

lemma shift_nn {l : ℝ} (hl : 1 ≤ l) : 0 ≤ shift l :=
  div_nonneg (Real.log_nonneg hl) (by linarith)

lemma shift_le {l : ℝ} (hl : 0 < l) : shift l ≤ 1/2 :=
  (div_le_iff₀ (by positivity : 0 < 2*l)).mpr (by linarith [Real.log_le_self hl.le])

lemma pow_Kcut {l : ℝ} (hl : 1 < l) :
    scaleH l ^ 1000 = Kcut l ^ shift l := by
  have h1 : 0 < l := by linarith
  have h2 := Real.log_pos hl
  rw [scaleH,Kcut,shift,Real.rpow_def_of_pos (exp_pos _),Real.log_exp,← Real.exp_nat_mul]
  push_cast
  congr 1
  field_simp
  ring

lemma pow_scale (l : ℝ) : scaleH l ^ 200 = exp l := by
  rw [scaleH,← Real.exp_nat_mul]
  push_cast
  ring_nf

lemma pow_shift (l : ℝ) (hl : 0 < l) :
    (exp l)^(shift l) = √l := by
  rw [Real.rpow_def_of_pos (exp_pos _),Real.log_exp,shift,Real.sqrt_eq_rpow,
    Real.rpow_def_of_pos hl]
  congr 1
  field_simp

end SmoothCOne
