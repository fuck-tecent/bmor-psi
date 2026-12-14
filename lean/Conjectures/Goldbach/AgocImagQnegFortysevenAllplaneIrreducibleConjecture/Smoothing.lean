import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Uniform

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.Smoothing.
Source revision ed5f9ad1fae47b9e47e3f3ddefb47291e498e689.
-/


open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Disc47

namespace Residues

variable {I : Idl} {f g : R → ℝ} {n : ℕ} {ε : ℝ}

theorem fibres (_hi : I ≠ 0) [Fintype (O ⧸ I)] (hf : Based I f) (c : ℤ) (n : ℕ) :
    (∑ x ∈ box c n, f x) = ∑ r : O ⧸ I, ((fibre I r c n).card:ℝ) * f (rep I r) := by
  unfold fibre
  simp_rw [card_filter,Nat.cast_sum,Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  simp only [Nat.cast_ite,Nat.cast_zero,Nat.cast_one,ite_mul,one_mul,zero_mul,
    sum_ite_eq,mem_univ,ite_true]
  exact hf (red_rep I (red I a)).symm

def step (n : ℕ) (f : R → ℝ) (b : R) : ℝ := (∑ x ∈ box 0 n, f (x+b)) / (n:ℝ)^2

theorem mean_error (hi : I ≠ 0) (hf : Based I f) (hn : 0 < n)
    (he : ε ≤ 1) (h : 252 * Real.sqrt (I.absNorm:ℝ) ≤ ε * n) (a : R) :
    |step n f a - mean I f| ≤ ε * mean I (fun x => |f x|) := by
  have := red_finite hi
  let := Fintype.ofFinite (O ⧸ I)
  have hn' : (0:ℝ) < (n:ℝ)^2 := by positivity
  have hm := mass_pos hi
  rw [← mean_shift hi hf a, ← mean_shift hi hf.abs a, step, fibres hi (hf.shift a),
    mean_eq hi,mean_eq hi,Finset.sum_div, Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
    ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
  have hc := area_error hi r 0 he h
  have bd : |((fibre I r 0 n).card : ℝ) / (n:ℝ)^2 - invN I| ≤ ε * invN I := by
    change |_ - (I.absNorm:ℝ)⁻¹| ≤ ε * (I.absNorm:ℝ)⁻¹
    change (0:ℝ) < I.absNorm at hm
    rw [← one_div,div_sub_div _ _ hn'.ne' hm.ne',abs_div,abs_of_pos (mul_pos hn' hm),
      div_le_iff₀ (mul_pos hn' hm)]
    convert hc using 1
    · ring_nf
    · field_simp
  convert mul_le_mul_of_nonneg_right bd (abs_nonneg (f (rep I r+a))) using 1
  · rw [← abs_mul]
    congr 1
    ring
  · ring

theorem Based.step (hf : Based I f) (n : ℕ) : Based I (step n f) := by
  intro a b h
  unfold Disc47.Residues.step
  congr 1
  exact sum_congr rfl fun x _ => hf (by rw [map_add,map_add,h])

theorem step_mean (hi : I ≠ 0) (hf : Based I f) (hn : 0 < n) :
    mean I (step n f) = mean I f := by
  have hs (x : R) : mean I (fun y => f (x+y)) = mean I f := by
    simpa only [add_comm x] using mean_shift hi hf x
  change mean I (fun y => (∑ x ∈ box 0 n, f (x+y)) / (n:ℝ)^2) = _
  rw [(mean I).divide,(mean I).sum]
  simp only [hs,sum_const,size_box,nsmul_eq_mul,Nat.cast_pow]
  field_simp

def smooth (n : ℕ) : ℕ → (R → ℝ) → R → ℝ
  | 0, f => f
  | k+1, f => step n (smooth n k f)

theorem Based.smooth (hf : Based I f) (n k : ℕ) : Based I (smooth n k f) := by
  induction k with
  | zero => exact hf
  | succ k ih => exact ih.step n

theorem smooth_mean (hi : I ≠ 0) (hf : Based I f) (hn : 0 < n) (k : ℕ) :
    mean I (smooth n k f) = mean I f := by
  induction k with
  | zero => rfl
  | succ k ih => exact (step_mean hi (hf.smooth n k) hn).trans ih

theorem smooth_small (hi : I ≠ 0) (hf : Based I f) (hn : 0 < n)
    (he₀ : 0 ≤ ε) (he : ε ≤ 1) (h : 252 * Real.sqrt (I.absNorm:ℝ) ≤ ε * n)
    (hz : mean I f = 0) (k : ℕ) (a : R) :
    |smooth n (k+1) f a| ≤ ε^(k+1) * mean I (fun x => |f x|) := by
  induction k generalizing a with
  | zero =>
    simpa only [smooth,hz,sub_zero,Nat.zero_add,pow_one] using mean_error hi hf hn he h a
  | succ k ih =>
    have ha := mean_error hi (hf.smooth n (k+1)) hn he h a
    rw [smooth_mean hi hf hn,hz,sub_zero] at ha
    refine ha.trans ?_
    have hb := (mean I).mono ih
    rw [mean_const hi] at hb
    refine (mul_le_mul_of_nonneg_left hb he₀).trans_eq ?_
    ring

end Residues
end Disc47
