import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Tickets

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.Marginal.
Source revision ed5f9ad1fae47b9e47e3f3ddefb47291e498e689.
-/


open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Disc47

open Mine41 Real Residues Sums MaynardFiniteRay

variable {I J p H F D : Idl} {B L X m n : ℝ} {a b z r : R} {u : Cl} {T : Finset Idl}


open Channel

def normalTickets (F : Idl) (L : ℝ) :=
  tickets L (lot L) (fun J => max L (limitLog F J L))

namespace Stage

variable {t : Pick}

theorem proper (h : Stage F D r B L) (ht : t ∈ normalTickets F L) :
    entry F t ≠ 0 ∧ ell (entry F t) ≤ 794/100*L ∧ Avoid (band B L) (entry F t) := by
  obtain ⟨hj,hp⟩ := mem_sigma.mp ht
  have hi := lot_rough hj
  have hq := band_rough hp
  have hf := h.line.fixed
  have hz := mul_ne_zero hf hi.1
  refine ⟨mul_ne_zero hq.1 hz,?_,?_⟩
  · rw [entry,ell_mul hq.1 hz,ell_mul hf hi.1]
    obtain ⟨_,ha,hu⟩ := mem_band.mp hp
    rcases le_max_iff.mp hu with h'|h'
    · exact False.elim (ha.not_ge h')
    unfold limitLog at h'
    linarith
  have he : Avoid (band B L) F := (h.data.low.sub (dvd_mul_right ..)).absent Subset.rfl
  exact Avoid.mul (primes_band B L) (avoid_of_rough hq)
    (Avoid.mul (primes_band B L) he (avoid_of_rough hi))

theorem normal_support (h : Stage F D r B L) (ht : t ∈ normalTickets F L)
    (ha : a ∈ gens (entry F t)) (hr : red (F*D) a = red (F*D) r) :
    a ∈ solo (F*D) r B L := by
  obtain ⟨he,hl,hh⟩ := h.proper ht
  rw [mem_solo,mem_disk (radius_pos _).le,mem_gens.mp ha]
  exact ⟨(ell_le he).mp hl,hr,hh⟩

theorem normal_upper (h : Stage F D r B L) (ha : a ∈ solo (F*D) r B L) :
    totalLog F (normalTickets F L) a ≤ 794/100*L := by
  by_cases he : prin a = 0
  · have hx : occurrences F (normalTickets F L) a = ∅ := by
      apply eq_empty_of_forall_notMem
      intro t ht
      obtain ⟨ht,hq⟩ := mem_filter.mp ht
      exact (h.proper ht).1 (hq.symm.trans he)
    rw [totalLog,hx,sum_empty]
    linarith [h.sound.pos]
  exact (log_total_le h.line.fixed (fun _ ht => ticket_prime ht) he).trans
    ((ell_le he).mpr ((mem_disk (radius_pos _).le).mp (mem_solo.mp ha).1))

theorem marginal (h : Stage F D r B L) :
    (∑ J ∈ lot L, pay F D r L J) ≤
      794/100*L*(mainTerm (F*D) B L * (10005/10000)) := by
  have hl : 0 ≤ 794/100*L := by linarith [h.sound.pos]
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.data.solo r) hl)
  unfold pay
  rw [← distributed]
  change income F D r (normalTickets F L) (fun _ => 1) ≤ _
  apply le_trans (income_le (fun _ ht => ticket_prime ht)
    (fun _ ht _ ha hr => h.normal_support ht ha hr))
  apply le_trans (sum_le_sum fun _ ha => h.normal_upper ha)
  rw [sum_const,nsmul_eq_mul,mul_comm]

theorem mainLower (h : Stage F D r B L) :
    source F D L ≤ 9*L*mainTerm (F*D) B L := by
  have hp := main_pos h.line.full h.data.source.low L
  have hw := h.floor (lot_rough (one_lot L)) (by rw [ell_one];linarith [h.sound.pos])
  rw [invN_one,mul_one] at hw
  have hh : pay F D r L 1 ≤ ∑ J ∈ lot L, pay F D r L J :=
    single_le_sum (fun _ _ => pay_nonneg ..) (one_lot _)
  linarith [hh.trans h.marginal,mul_pos h.sound.pos hp]

end Stage
end Disc47
