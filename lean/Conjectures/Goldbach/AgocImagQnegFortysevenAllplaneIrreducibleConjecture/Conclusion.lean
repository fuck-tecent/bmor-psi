import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Alignment

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.Conclusion.
Source revision ed5f9ad1fae47b9e47e3f3ddefb47291e498e689.
-/


open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Disc47

open Mine41 Real Residues Sums MaynardFiniteRay

variable {I J p H F D : Idl} {B L X m n : ℝ} {a b z r : R} {u : Cl} {T : Finset Idl}


theorem pigeonhole (hz : ShortShift L z)
    (hl : ((deficient H r z B L).card:ℝ) + (deficient H (z-r) z B L).card <
      (duo H r z B L).card) :
    ∃ u v : R, Irreducible u ∧ Irreducible v ∧ u+v=z := by
  by_contra h
  let S := duo H r z B L
  have h₁ : (S.filter (fun a => ¬Irreducible a)).card ≤
      (deficient H r z B L).card := by
    apply card_le_card
    intro a ha
    obtain ⟨ha,hn⟩ := mem_filter.mp ha
    obtain ⟨ha,hr,hh,ht⟩ := mem_duo.mp ha
    exact mem_deficient.mpr ⟨outer_subset L ha,hr,hh,ht,hn⟩
  have h₂ : (S.filter Irreducible).card ≤ (deficient H (z-r) z B L).card := by
    apply card_le_card_of_injOn (z-·) _ (fun _ _ _ _ he => sub_right_inj.mp he)
    intro a ha
    obtain ⟨ha,hu⟩ := mem_filter.mp ha
    obtain ⟨ha,hr,hh,ht⟩ := mem_duo.mp ha
    refine mem_deficient.mpr ⟨swap_shift ha hz,by rw [map_sub,map_sub,hr],ht,?_,?_⟩
    · rw [sub_sub_cancel];exact hh
    · exact fun hv => h ⟨a,z-a,hu,hv,add_sub_cancel ..⟩
  have ht := add_le_add h₂ h₁
  rw [card_filter_add_card_filter_not] at ht
  have he := Nat.cast_le (α:=ℝ) |>.mpr ht
  rw [Nat.cast_add,add_comm] at he
  exact hl.not_ge he

theorem nonzero_sum (z : R) (hz : z ≠ 0) :
    ∃ u v : R, Irreducible u ∧ Irreducible v ∧ u+v=z := by
  have hn := prin_nz hz
  obtain ⟨B,hb,he⟩ := (Sieve.base.and (eventually_ge_atTop (ell (prin z)))).exists
  obtain ⟨H,r,hH,hl,h₁,h₂⟩ := pick z hb.low
  obtain ⟨L,hL,hz',ha,hc⟩ := ((local_ok hb hH hl).and ((tiny_fixed z).and
    ((h₁.bound hb hl hn he).and (h₂.bound hb hl hn he)))).exists
  have hg : Good (band B L) z :=
    (Avoid.of_small hn (fun _ hp => he.trans_lt (mem_band.mp hp).2.1)).good
  have hd := hL.duo hg r
  have hv := joint_pos hH hb.low L
  apply pigeonhole (H:=H) (r:=r) (B:=B) hz'
  norm_num [allowance] at ha hc
  linarith

theorem representation (z : R) :
    ∃ u v : R, Irreducible u ∧ Irreducible v ∧ u+v=z := by
  by_cases hz : z = 0
  · obtain ⟨a,_,ha,_,_⟩ := nonzero_sum 1 one_ne_zero
    have h : Associated a (-a) := ⟨(-1 : Rˣ),by simp⟩
    exact ⟨a,-a,ha,h.irreducible ha,by rw [add_neg_cancel,hz]⟩
  exact nonzero_sum z hz

end Disc47
