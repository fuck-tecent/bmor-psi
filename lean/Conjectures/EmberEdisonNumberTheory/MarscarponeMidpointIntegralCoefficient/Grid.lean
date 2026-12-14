import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum

/-
SPDX-License-Identifier: MIT
https://github.com/Marscarponetomako/goldbach-chen-window/blob/cb9da13f0af6d4e7a08c658a022ef6ef2ed5363d/lean/midpoint-window/MidpointGrid.lean
Adapted for Goldbach.
MIT License

Copyright (c) 2026 Yanhao Huang and Contributors from the Goldbach Open Conjecture

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the ”Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED ”AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

namespace MidpointGrid

def cells : Nat := 16384
def scale : Nat := 10^13

 
def block {α : Type} [Add α] (f : Nat → α) : Nat → Nat → α
  | 0, start => f start
  | k+1, start => block f k start + block f k (start + 2^k)



 
def poly8 (n d : Nat) : Nat :=
  1260*n*(2*d-n)*d^6 + 210*n^3*(4*d-3*n)*d^4 +
    84*n^5*(6*d-5*n)*d^2 + 45*n^7*(8*d-7*n)

 
def creditTick (j : Nat) : Nat :=
  let den := 120*cells
  let v := 37*cells + 6*(j+1)
  let d := 37*cells
  let n := 46*cells-v
  (scale * poly8 n d * den^2) / (2520*d^8*v*(den-v))

 
def costTick (j : Nat) : Nat :=
  let den := 120*cells
  let v := 37*cells + 3*j
  let n := den-3*v
  let poly9 := v * poly8 n v + 280*n^9
  let bot := 2520*v^9*v*(den-v)
  (scale*poly9*den^2 + bot - 1) / bot

def creditSum := block creditTick 14 0
def costSum := block costTick 14 0


set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem creditSum_eq : creditSum = 110998734144306384 := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem costSum_eq : costSum = 83294278437421584 := by decide +kernel

def credit : ℚ := ((creditSum : ℚ) - costSum) / (20*cells*scale : ℚ)

theorem credit_gt : (845472 / 10^8 : ℚ) < credit := by
  norm_num [credit, creditSum_eq, costSum_eq, cells, scale]

def cubicTicks : Nat := 33940845657

 
theorem logCube_le : Real.log (43/37 : ℝ)^3 ≤ (cubicTicks : ℝ)/scale := by
  let t : ℝ := 1502822030494 / 10^13
  have ht : 0 ≤ t := by norm_num [t]
  have hl : Real.log (43/37 : ℝ) ≤ t := by
    apply (Real.log_le_iff_le_exp (by norm_num)).2
    have h := Real.sum_le_exp_of_nonneg ht 10
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ, Nat.factorial_succ, t]
  calc
    _ ≤ t^3 := pow_le_pow_left₀ (Real.log_nonneg (by norm_num)) hl 3
    _ ≤ _ := by norm_num [t, cubicTicks, scale]



 
def outerTick (diff j : Nat) : Int :=
  let d := 8000*cells
  let xn := 784*cells + 701*j
  let bn := 2970*cells - xn
  let leftDen := 20*cells*(xn+701)*(bn-701)
  let rightDen := 37*xn*bn*(60*d-83*bn)
  let lhs : Nat := diff*d^2*rightDen
  let rhs : Nat := cubicTicks*2400*d^3*leftDen
  ((lhs : Int) - (rhs : Int)) / ((leftDen*rightDen : Nat) : Int)

def outerSum := block (outerTick (creditSum-costSum)) 14 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem outerSum_eq : outerSum = 15724728090900333 := by
  unfold outerSum
  rw [creditSum_eq, costSum_eq]
  decide +kernel

 
def gain : ℚ := (outerSum : ℚ) * 701 / (8000*cells*scale : ℚ)

theorem gain_eq : gain = 11023034391721133433 / 1310720000000000000000 := by
  norm_num [gain, outerSum_eq, cells, scale]

theorem gain_gt : (840990/10^8 : ℚ) < gain := by rw [gain_eq]; norm_num

 
theorem penaltyLog_le :
    Real.log (185769/185481 : ℝ) ≤ 15515154627492 / 10^16 := by
  let t : ℝ := 15515154627492 / 10^16
  apply (Real.log_le_iff_le_exp (by norm_num)).2
  have h := Real.sum_le_exp_of_nonneg (show 0 ≤ t by norm_num [t]) 6
  refine le_trans ?_ h
  norm_num [Finset.sum_range_succ, Nat.factorial_succ, t]

 
theorem net_ge :
    (515753713 / 10^13 : ℝ) ≤
      (gain : ℝ) - (1600/297) * Real.log (185769/185481 : ℝ) := by
  rw [gain_eq]
  push_cast
  linarith only [penaltyLog_le]




end MidpointGrid
