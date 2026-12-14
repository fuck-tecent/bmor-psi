import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Averaging

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.Frame.
Source revision ed5f9ad1fae47b9e47e3f3ddefb47291e498e689.
-/


open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Disc47

namespace Residues
variable {ι : Type*} {s : Finset ι} {F : ι → R → ℝ} {W : ι → ℝ} {T ε : ℝ}
    {n k : ℕ} {i j : ι}

/-- Only moduli for pairs of rows enter the bound. -/
structure Orthogonal (s : Finset ι) (F : ι → R → ℝ) (W : ι → ℝ) (T : ℝ) : Prop where
  row : ∀ i ∈ s, ∃ I : Idl, I ≠ 0 ∧ Real.sqrt (mass I) ≤ T ∧
    Based I (F i) ∧ mean I (fun a => F i a ^ 2) = W i
  pair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∃ I : Idl, I ≠ 0 ∧ Real.sqrt (mass I) ≤ T ∧
    Based I (F i) ∧ Based I (F j) ∧ mean I (fun a => F i a * F j a) = 0

namespace Orthogonal

theorem nonneg (h : Orthogonal s F W T) (hi : i ∈ s) : 0 ≤ W i := by
  obtain ⟨I,_,_,_,hw⟩ := h.row i hi
  rw [← hw]
  exact (mean I).nonneg _ fun a => sq_nonneg _

theorem agreed (h : Orthogonal s F W T) (hi : i ∈ s)
    {I : Idl} (hn : I ≠ 0) (hf : Based I (F i)) : mean I (fun a => F i a ^ 2) = W i := by
  obtain ⟨J,hj,_,hg,hw⟩ := h.row i hi
  exact (mean_change hn hj hf.square hg.square).trans hw

theorem smoothed (h : Orthogonal s F W T) (hi : i ∈ s) (hj : j ∈ s)
    (hn : 0 < n) (he : 0 ≤ ε) (hu : ε ≤ 1) (hT : 252*T ≤ ε*n) (k : ℕ) (a : R) :
    smooth n (k+1) (fun x => F i x * F j x) a ≤
      (if i = j then 2 * W i else 0) + ε^(k+1) * (W i + W j) := by
  by_cases e : i = j
  · subst j
    simp only [ite_true,← sq]
    obtain ⟨I,hi',hI,hf,hw⟩ := h.row i hi
    have hb : 252 * Real.sqrt (I.absNorm:ℝ) ≤ 1 * n :=
      (mul_le_mul_of_nonneg_left hI (by norm_num : (0:ℝ) ≤ 252)).trans
        (hT.trans (mul_le_mul_of_nonneg_right hu (by positivity)))
    have hc := smooth_diag hi' hf.square (fun _ => sq_nonneg _) hn hb k a
    rw [hw] at hc
    have := h.nonneg hi
    exact hc.trans (le_add_of_nonneg_right (by positivity))
  rw [ite_eq_right e,zero_add]
  obtain ⟨I,hi',hI,hf,hg,hz⟩ := h.pair i hi j hj e
  have h₁ := smooth_small hi' (hf.mul hg) hn he hu
    ((mul_le_mul_of_nonneg_left hI (by norm_num : (0:ℝ) ≤ 252)).trans hT) hz k a
  refine (le_abs_self _).trans (h₁.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  rw [← h.agreed hi hi' hf,← h.agreed hj hi' hg,← (mean I).add]
  apply (mean I).mono
  intro x
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (F i x + F j x),sq_nonneg (F i x - F j x)]

theorem point (h : Orthogonal s F W T)
    (hn : 0 < n) (he : 0 ≤ ε) (hu : ε ≤ 1) (hT : 252*T ≤ ε*n)
    (hc : ε^(k+1) * s.card ≤ 1) (a : R) :
    smooth n (k+1) (fun x => (∑ i ∈ s, F i x)^2) a ≤ 4 * ∑ i ∈ s, W i := by
  have heq (x : R) : (∑ i ∈ s, F i x)^2 = ∑ i ∈ s, ∑ j ∈ s, F i x * F j x := by
    rw [sq,Finset.sum_mul]
    simp only [Finset.mul_sum]
  simp only [heq,smooth_sum]
  refine (sum_le_sum fun i hi => sum_le_sum fun j hj => h.smoothed hi hj hn he hu hT k a).trans ?_
  rw [show (∑ i ∈ s, ∑ j ∈ s,
      ((if i = j then 2 * W i else 0) + ε^(k+1) * (W i + W j))) =
      2 * (∑ i ∈ s, W i) + 2 * (ε^(k+1) * s.card) * ∑ i ∈ s, W i from ?_]
  · have hw := sum_nonneg (s:=s) (fun i hi => h.nonneg hi)
    linarith [mul_le_mul_of_nonneg_right hc hw]
  simp only [sum_add_distrib, sum_ite_eq, ← Finset.mul_sum,sum_const,nsmul_eq_mul]
  rw [sum_congr rfl (show ∀ i ∈ s, (if i ∈ s then 2*W i else 0) = 2 * W i
    from fun _ hi => ite_eq_left hi),← Finset.mul_sum]
  ring

theorem large_sieve (h : Orthogonal s F W T)
    (hn : 0 < n) (he : 0 ≤ ε) (hu : ε ≤ 1) (hT : 252*T ≤ ε*n)
    (hc : ε^(k+1) * s.card ≤ 1) (c : ℤ) (d : ℕ) :
    (∑ x ∈ box c d, (∑ i ∈ s, F i x)^2) ≤
      ((d:ℝ) + ((k:ℝ)+1)*n)^2 * (4 * ∑ i ∈ s, W i) := by
  refine (spread (fun _ => sq_nonneg _) hn (k+1) c d).trans ?_
  refine (sum_le_sum (fun a _ => h.point hn he hu hT hc a)).trans_eq ?_
  rw [sum_const,size_box,nsmul_eq_mul]
  push_cast
  ring

end Orthogonal
end Residues
end Disc47
