import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Smoothing

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.Averaging.
Source revision ed5f9ad1fae47b9e47e3f3ddefb47291e498e689.
-/


open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Disc47

namespace Residues
variable {I J : Idl} {f g : R → ℝ} {n : ℕ} {ε : ℝ}

theorem mean_change (hi : I ≠ 0) (hj : J ≠ 0) (hf : Based I f) (hg : Based J f) :
    mean I f = mean J f := by
  have := red_finite hj
  let := Fintype.ofFinite (O ⧸ J)
  calc
    _ = mean J (fun y => mean I (fun x => f (x+y))) := by
      simp only [mean_shift hi hf,mean_const hj]
    _ = mean I (fun x => mean J (fun y => f (x+y))) := by
      simp only [mean_eq hj,(mean I).mul,(mean I).sum]
    _ = mean J f := by
      have he (a : R) : mean J (fun y => f (a+y)) = mean J f := by
        simpa only [add_comm a] using mean_shift hj hg a
      simp only [he,mean_const hi]

theorem step_nonneg (hf : ∀ a, 0 ≤ f a) (n : ℕ) (a : R) : 0 ≤ step n f a :=
  div_nonneg (sum_nonneg fun _ _ => hf _) (sq_nonneg _)

theorem step_upper (hn : 0 < n) {c : ℝ} (h : ∀ a, f a ≤ c) (a : R) : step n f a ≤ c := by
  apply (div_le_iff₀ (by positivity : 0 < (n:ℝ)^2)).mpr
  refine (sum_le_sum (fun i _ => h (i+a))).trans_eq ?_
  rw [sum_const, size_box, nsmul_eq_mul, Nat.cast_pow, mul_comm]

theorem smooth_nonneg (hf : ∀ a, 0 ≤ f a) (n k : ℕ) : ∀ a, 0 ≤ smooth n k f a := by
  induction k with
  | zero => exact hf
  | succ k ih => exact step_nonneg ih n

theorem smooth_diag (hi : I ≠ 0) (hf : Based I f) (hp : ∀ a, 0 ≤ f a) (hn : 0 < n)
    (h : 252 * Real.sqrt (I.absNorm:ℝ) ≤ 1 * n) (k : ℕ) (a : R) :
    smooth n (k+1) f a ≤ 2 * mean I f := by
  have hu := (abs_le.mp (mean_error hi (hf.smooth n k) hn le_rfl h a)).2
  simp only [abs_of_nonneg (smooth_nonneg hp n k _),smooth_mean hi hf hn, one_mul] at hu
  rw [smooth]
  linarith

theorem smooth_sum {ι : Type*} (s : Finset ι) (F : ι → R → ℝ) (n k : ℕ) (a : R) :
    smooth n k (fun x => ∑ i ∈ s, F i x) a = ∑ i ∈ s, smooth n k (F i) a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    simp only [smooth,step,ih]
    rw [sum_comm,Finset.sum_div]

theorem spread_once (hf : ∀ a, 0 ≤ f a) {c : ℤ} {d : ℕ} (hn : 0 < n) :
    (∑ x ∈ box c d, f x) ≤ ∑ a ∈ box (c-n) (d+n), step n f a := by
  have shift (x : R) (hx : x ∈ box 0 n) :
      (∑ a ∈ box c d, f a) ≤ ∑ a ∈ box (c-n) (d+n), f (x+a) := by
    let e : R ↪ R := ⟨fun a => a-x, fun _ _ h => sub_left_inj.mp h⟩
    have hb : (box c d).map e ⊆ box (c-n) (d+n) := by
      intro a ha
      obtain ⟨b,hb,rfl⟩ := mem_map.mp ha
      change b-x ∈ _
      rw [mem_box] at hb hx ⊢
      change _ ≤ b.re-x.re ∧ b.re-x.re < _ ∧ _ ≤ b.im-x.im ∧ b.im-x.im < _
      omega
    have hu := sum_le_sum_of_subset_of_nonneg (f:=fun a => f (x+a)) hb (fun _ _ _ => hf _)
    rw [sum_map] at hu
    have he (a : R) : x + e a = a := by change x+(a-x) = a; abel
    simpa only [he] using hu
  simp only [step]
  rw [← Finset.sum_div,sum_comm,le_div_iff₀ (by positivity : 0 < (n:ℝ)^2)]
  have hb := sum_le_sum shift
  rw [sum_const,size_box,nsmul_eq_mul,Nat.cast_pow,mul_comm] at hb
  exact hb

theorem spread (hf : ∀ a, 0 ≤ f a) (hn : 0 < n) (k : ℕ) (c : ℤ) (d : ℕ) :
    (∑ x ∈ box c d, f x) ≤
      ∑ a ∈ box (c-↑(k*n)) (d+k*n), smooth n k f a := by
  induction k with
  | zero => simp [smooth]
  | succ k ih =>
    refine ih.trans ?_
    rw [Nat.succ_mul,← add_assoc,Nat.cast_add,← sub_sub,smooth]
    exact spread_once (smooth_nonneg hf n k) hn

end Residues
end Disc47
