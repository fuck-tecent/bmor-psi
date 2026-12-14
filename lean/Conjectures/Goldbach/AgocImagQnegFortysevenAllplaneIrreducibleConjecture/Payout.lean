import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Cells

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.Payout.
Source revision ed5f9ad1fae47b9e47e3f3ddefb47291e498e689.
-/


open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Disc47

open Mine41 Real Residues Sums MaynardFiniteRay

variable {I J p H F D : Idl} {B L X m n : ℝ} {a b z r : R} {u : Cl} {T : Finset Idl}


open Channel

def outgoing (B L : ℝ) (z a : R) := bit (safe (meetZ z) (band B L) a)

theorem batch_sum (F D : Idl) (r : R) (L : ℝ) (u : Cl) (f : R → ℝ) :
    income F D r (batch F L u) f =
      ∑ i ∈ (rejected F L u).image tag,
        law F D r ((rejected F L u).filter (fun J => tag J = i)) L (endAt F L i) f := by
  let T := rejected F L u
  rw [income,batch,tickets,sum_sigma,← sum_fibers_eq T (T.image tag) tag _
    (fun J hJ => mem_image_of_mem tag hJ)]
  refine sum_congr rfl fun i hi => ?_
  change _ = pairs _ _ _ _ _ _ _
  rw [pairs]
  simp_rw [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun J hJ => ?_
  simp only [liftMax,(mem_filter.mp hJ).2,entry]

namespace Stage

theorem batch_sieve (h : Stage F D r B L) (hz : Good (band B L) z) (u : Cl) :
    income F D r (batch F L u) (outgoing B L z) ≤
      income F D r (batch F L u) (fun _ => 1) * V freq (band B L) * (1027/1000) +
      radius L * loss L 20 := by
  let U := (rejected F L u).image tag
  let Z (i : ℕ) := Channel.law F D r ((rejected F L u).filter (fun J => tag J = i)) L (endAt F L i)
  have hl : 2 ≤ L := by linarith [h.data.big]
  have hp := h.sound.pos
  have hh (i) (hi : i ∈ U) : Z i (outgoing B L z) ≤
      Z i (fun _ => 1)* V freq (band B L)*(1027/1000)+ radius L * loss L 22 := by
    obtain ⟨h₁,h₂,h₃,h₄,_⟩ := h.bounds hi
    have hr (j) (hj : j ∈ (rejected F L u).filter (fun J => tag J = i)) :=
      (reject_data (mem_filter.mp hj).1).2.1
    have ht (j) (hj : j ∈ (rejected F L u).filter (fun J => tag J = i)) :
        mass j ≤ exp (stop i) := by
      rw [← (mem_filter.mp hj).2]
      exact (ell_le (hr j hj).1).mp (tag_bounds (hr j hj).1).2.le
    apply le_trans (h.line.paid h.law h.large h.data.source h.data.low hz hr ht h₁ h₂ h₃ h₄)
    refine add_le_add le_rfl ?_
    have he := mul_le_mul (h.box_total hi)
      (loss_anti (by linarith : 1 ≤ L) (show 22+1 ≤ 1750 by decide)) (loss_pos _ _).le
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (radius_pos L).le)
    rw [mul_assoc 2] at he
    exact he.trans (loss_pay hp (radius_pos L).le 22 hl)
  rw [batch_sum,batch_sum]
  apply (sum_le_sum hh).trans
  rw [sum_add_distrib,← sum_mul,← sum_mul,sum_const,nsmul_eq_mul]
  refine add_le_add le_rfl ?_
  apply le_trans (mul_le_mul_of_nonneg_right (h.batches u)
    (mul_nonneg (radius_pos _).le (loss_pos _ _).le))
  rw [mul_left_comm,loss_mul hp 2 20]

theorem payout (h : Stage F D r B L) (hz : Good (band B L) z) (u : Cl) :
    income F D r (batch F L u) (outgoing B L z) ≤
      allowance u * (794/100*L*(mainTerm (F*D) B L * (10005/10000))) *
        V freq (band B L) * (1027/1000) + radius L * loss L 20 := by
  apply (h.batch_sieve hz u).trans
  have ht : rejected F L u ⊆ lot L := filter_subset _ _
  have hc := h.savings (u:=u) (v:=liftMax F L) ht
    (fun _ hj => (mem_filter.mp hj).2.1) (fun _ hj => (reject_data hj).2.2.2.2)
    (fun _ hj => lift_upper (lot_rough (ht hj)).1 _ _)
  rw [batch,distributed]
  have hv := (Sieve.switched_dim.regular h.data.source.low L).V_pos
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (hc.trans (mul_le_mul_of_nonneg_left h.marginal (allowance_pos u).le)) hv.le)
      (by norm_num)) le_rfl

end Stage
end Disc47
