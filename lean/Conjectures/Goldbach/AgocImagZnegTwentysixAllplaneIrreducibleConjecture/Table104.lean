import Mathlib
import Conjectures.Goldbach.AgocImagZnegFortyoneAllplaneIrreducibleConjecture.Budgets
import Conjectures.Goldbach.AgocImagZnegTwentysixAllplaneIrreducibleConjecture.Table10400
import Conjectures.Goldbach.AgocImagZnegTwentysixAllplaneIrreducibleConjecture.Table10401
import Conjectures.Goldbach.AgocImagZnegTwentysixAllplaneIrreducibleConjecture.Table10402
import Conjectures.Goldbach.AgocImagZnegTwentysixAllplaneIrreducibleConjecture.Table10403
import Conjectures.Goldbach.AgocImagZnegTwentysixAllplaneIrreducibleConjecture.Table10404
import Conjectures.Goldbach.AgocImagZnegTwentysixAllplaneIrreducibleConjecture.Table10405
import Conjectures.Goldbach.AgocImagZnegTwentysixAllplaneIrreducibleConjecture.Table10406
import Conjectures.Goldbach.AgocImagZnegTwentysixAllplaneIrreducibleConjecture.Table10407
import Conjectures.Goldbach.AgocImagZnegTwentysixAllplaneIrreducibleConjecture.Table10408
import Conjectures.Goldbach.AgocImagZnegTwentysixAllplaneIrreducibleConjecture.Table10409
import Conjectures.Goldbach.AgocImagZnegTwentysixAllplaneIrreducibleConjecture.Table10410
import Conjectures.Goldbach.AgocImagZnegTwentysixAllplaneIrreducibleConjecture.Table10411

/- Based on andrewli06's discriminant -164 proof, Goldbach commit
1473f4907f8dd76f7c09fd1cc7ca7a9f5de3ceac (Apache-2.0).
Here the sieve is refined for the six ideal classes of discriminant -104. -/

open Finset Mine41 SieveCertificate
noncomputable section
namespace FineCert

def prob (n : ℕ) : ℕ :=
  bif Nat.blt n 30720 then
    bif Nat.blt n 15360 then
      bif Nat.blt n 5120 then
        block0 n
      else
        bif Nat.blt n 10240 then
          block1 n
        else
          block2 n
    else
      bif Nat.blt n 20480 then
        block3 n
      else
        bif Nat.blt n 25600 then
          block4 n
        else
          block5 n
  else
    bif Nat.blt n 46080 then
      bif Nat.blt n 35840 then
        block6 n
      else
        bif Nat.blt n 40960 then
          block7 n
        else
          block8 n
    else
      bif Nat.blt n 51200 then
        block9 n
      else
        bif Nat.blt n 56320 then
          block10 n
        else
          block11 n

def testCell (i : ℕ) : Bool :=
  let n := i+1
  Nat.blt (n * prob (n+1) + 2 * prob (n-7500)) ((n+2) * prob n)

def blockTest (b : ℕ) : Bool :=
  everyBelow (fun j => testCell (5000*b+j)) 5000

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 48000 in
theorem pass0 : blockTest 0 = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 48000 in
theorem pass1 : blockTest 1 = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 48000 in
theorem pass2 : blockTest 2 = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 48000 in
theorem pass3 : blockTest 3 = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 48000 in
theorem pass4 : blockTest 4 = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 48000 in
theorem pass5 : blockTest 5 = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 48000 in
theorem pass6 : blockTest 6 = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 48000 in
theorem pass7 : blockTest 7 = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 48000 in
theorem pass8 : blockTest 8 = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 48000 in
theorem pass9 : blockTest 9 = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 48000 in
theorem pass10 : blockTest 10 = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 48000 in
theorem pass11 : blockTest 11 = true := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 48000 in
theorem low_spec (n : ℕ) (hn : n ∈ Icc 1 60000) :
    n * prob (n+1) + 2 * prob (n-7500) < (n+2) * prob n := by
  have hh (b : ℕ) (hb : b < 12) : blockTest b = true := by
    interval_cases b
    · exact pass0
    · exact pass1
    · exact pass2
    · exact pass3
    · exact pass4
    · exact pass5
    · exact pass6
    · exact pass7
    · exact pass8
    · exact pass9
    · exact pass10
    · exact pass11

  obtain ⟨ha,hb⟩ := mem_Icc.mp hn
  cases n with
  | zero => omega
  | succ i =>
    have h := everyBelow_spec (hh (i/5000) (by omega)) (i % 5000) (by omega)
    rw [Nat.div_add_mod] at h
    simpa only [testCell,Nat.blt_eq] using h

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 48000 in
theorem low_begin : prob 0 = 0 ∧ prob 1 = 5603400000000 := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 48000 in
theorem lower_minorant :
    Minorant 7500 60000 (stepMass prob 1000000000000000000000) := by
  intro n hn _
  have hl : (n:ℝ) * prob (n+1) + 2 * prob (n-7500) < (n+2:ℝ) * prob n := by
    exact_mod_cast low_spec n hn
  rw [← mul_sum,sum_reverse n 7500,sum_step_Ico _ _ _ _ (Nat.sub_le _ _),stepMass]
  push_cast
  linarith

def A := stepMass prob 1000000000000000000000
def F (n : ℕ) : ℝ := ((prob (n+1):ℝ) - 10000000000000000) / 1000000000000000000000

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 48000 in
theorem A_minorant : Minorant 7500 60000 A := lower_minorant
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 48000 in
theorem A_start : A 0 = 5603400000000/1000000000000000000000 := by
  rw [A,stepMass,low_begin.1,low_begin.2]
  norm_num

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 48000 in
theorem F_eq (n : ℕ) : F n = (∑ i ∈ range (n+1), A i) - 1/100000 := by
  unfold A F
  rw [sum_step,low_begin.1]
  push_cast
  ring

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 48000 in
theorem hupper_7500 : hupper 7500 = 9499944472 := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 48000 in
theorem hsum_7500 : hsum 7500 ≤ 9499945/1000000 := by
  have h := hsum_le 7500
  rw [hupper_7500] at h
  push_cast at h
  linarith

open Real

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 48000 in
theorem start_lt : A 0 < exp (-2 * hsum 7500) := by
  rw [A_start]
  apply (mul_lt_mul_iff_left₀ (exp_pos 19)).mp
  rw [← exp_add]
  have h : exp 19 ≤ (2.7182818286:ℝ)^19 := by
    rw [show (19:ℝ) = (19:ℕ)*1 by norm_num,exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le _
  linarith [add_one_le_exp (-2 * hsum 7500 + 19),hsum_7500]

end FineCert
end
