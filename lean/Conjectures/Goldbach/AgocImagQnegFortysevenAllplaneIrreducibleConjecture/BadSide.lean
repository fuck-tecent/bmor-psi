import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Exceptions

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.BadSide.
Source revision ed5f9ad1fae47b9e47e3f3ddefb47291e498e689.
-/


open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Disc47

open Mine41 Real Residues Sums MaynardFiniteRay

variable {I J p H F D : Idl} {B L X m n : ℝ} {a b z r : R} {u : Cl} {T : Finset Idl}


def Complete (B : ℝ) (I : Idl) := ∀ p : Idl, Prime p → ell p ≤ B → p ∣ I

theorem Channel.reduce (h : Channel F D r) (hB : 2 ≤ B) (hd : Complete B D)
    (hr : red (F*D) a = red (F*D) r) (hh : Avoid (band B L) (prin a)) :
    ∃ I, prin a = F*I ∧ Rough L I := by
  have same (J : Idl) (hj : J ∣ F*D) : J ∣ prin a ↔ J ∣ prin r := by
    rw [← red_iff_dvd,← red_iff_dvd,red_lower (Ideal.dvd_iff_le.mp hj) hr]
  obtain ⟨I,hi⟩ := (same F (dvd_mul_right ..)).mpr h.common
  have avoid (p : Idl) (hp : Prime p) (he : ell p ≤ B) : ¬ p ∣ I := by
    intro h₁
    have hx := hd _ hp he
    exact h.exactness _ hp hx ((same (F*p) (mul_dvd_mul_left _ hx)).mp
      (by rw [hi];exact mul_dvd_mul_left _ h₁))
  have hn : I ≠ 0 := fun he => avoid _ ram_prime (by linarith [ell_ram]) (by rw [he];simp)
  refine ⟨I,hi,hn,?_⟩
  intro p hp hv
  by_contra! hu
  have hb := lt_of_not_ge fun hh => avoid p hp hh hv
  exact hh p (mem_band.mpr ⟨hp,hb,hu⟩) (hv.trans (by rw [hi];exact dvd_mul_left ..))

def deficient (H : Idl) (r z : R) (B L : ℝ) :=
  (disk (extent L)).filter (fun a => red H a = red H r ∧
    Avoid (band B L) (prin a) ∧ Avoid (band B L) (prin (z-a)) ∧ ¬Irreducible a)

theorem mem_deficient : a ∈ deficient H r z B L ↔
    a ∈ disk (extent L) ∧ red H a = red H r ∧
      Avoid (band B L) (prin a) ∧ Avoid (band B L) (prin (z-a)) ∧ ¬Irreducible a := mem_filter

namespace Stage

theorem weighted_bad (h : Stage F D r B L) (hd : Complete B D) (hf : Mode u F) (z : R) :
    793/100*L*((deficient (F*D) r z B L \ exceptions L).card:ℝ) ≤
      income F D r (batch F L u) (outgoing B L z) := by
  have hl (a) (ha : a ∈ deficient (F*D) r z B L \ exceptions L) :
      793/100*L ≤ totalLog F (batch F L u) a := by
    obtain ⟨ha,he⟩ := mem_sdiff.mp ha
    obtain ⟨ha,hr,hh,_,hb⟩ := mem_deficient.mp ha
    obtain ⟨I,hi,hI⟩ := h.line.reduce h.data.source.low hd hr hh
    obtain ⟨hs,hs'⟩ := small_or_clean h.data.big ha h.line.fixed h.small hI hi he
    exact hs.trans (earns_total h.data.big hI hs' h.line.fixed hf hi ha hb)
  have hs (a) (ha : a ∈ deficient (F*D) r z B L \ exceptions L) :
      red (F*D) a = red (F*D) r ∧ outgoing B L z a = 1 := by
    obtain ⟨_,hr,_,hh,_⟩ := mem_deficient.mp (mem_sdiff.mp ha).1
    exact ⟨hr,bit_yes ((safe_meetZ ..).mpr hh)⟩
  have he := (sum_le_sum hl).trans (le_income (fun _ ht => ticket_prime ht)
    (fun _ => bit_nonneg _) hs)
  rwa [sum_const,nsmul_eq_mul,mul_comm] at he

theorem lower_joint (h : Stage F D r B L) :
    source F D L ≤ 9 * L^5 * jointTerm (F*D) B L := by
  have hm := main_pos h.line.full h.data.source.low L
  have hv := (Sieve.switched_dim.regular h.data.source.low L).V_pos
  have hi := h.data.source.inv Sieve.switched_dim (by linarith [h.data.big] : 1 ≤ L)
  rw [inv_le_iff_one_le_mul₀ hv] at hi
  apply h.mainLower.trans
  rw [jointTerm]
  have hh := mul_le_mul_of_nonneg_left hi (mul_pos h.sound.pos hm).le
  linarith

def Budgeted (F D : Idl) (L : ℝ) :=
  90000 / (residueDensity D * invN F) ≤ L ∧ ((exceptions L).card:ℝ) ≤ radius L * loss L 20

theorem budgeted (F D : Idl) : ∀ᶠ L in atTop, Budgeted F D L :=
  (eventually_ge_atTop _).and exceptions_small

theorem residual (h : Stage F D r B L) (he : Budgeted F D L) :
    radius L * loss L 20 ≤ jointTerm (F*D) B L / 10000 := by
  have hv := joint_pos h.line.full h.data.source.low L
  have hp := h.sound.pos
  have hc := mul_pos (residueDensity_bounds h.line.modulus).1 (invN_pos h.line.fixed)
  have hx := h.lower_joint
  rw [source,show residueDensity D * (radius L * invN F) =
    (residueDensity D * invN F)*radius L by ring] at hx
  have hl := (div_le_iff₀ hc).mp he.1
  have h₁ : 90000 ≤ (residueDensity D * invN F) * L := by linarith
  apply (mul_le_mul_iff_right₀ (mul_pos hc hp)).mp
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (loss_anti (by linarith [h.data.big] : 1 ≤ L) (by decide : 6 ≤ 20)) (radius_pos L).le)
      (mul_pos hc hp).le)
  have ht : L^6 * loss L 6 = 1 := by
    rw [loss_mul hp 6 0]
    simp [loss]
  have hr := mul_le_mul_of_nonneg_right hx (mul_pos hp (loss_pos L 6)).le
  have hs := congrArg (fun y => y * jointTerm (F*D) B L) ht
  linarith [mul_le_mul_of_nonneg_right h₁ hv.le]


theorem deficiency (h : Stage F D r B L) (hd : Complete B D) (hf : Mode u F)
    (he : Budgeted F D L) (hz : Good (band B L) z) :
    ((deficient (F*D) r z B L).card:ℝ) ≤
      (1029/1000*allowance u+2/10000) * jointTerm (F*D) B L := by
  let S := deficient (F*D) r z B L
  have hw := (h.weighted_bad hd hf z).trans ((h.payout hz u).trans
    (add_le_add le_rfl (h.residual he)))
  have hv := joint_pos h.line.full h.data.source.low L
  have hl := h.sound.pos
  have hs : ((S \ exceptions L).card:ℝ) ≤
      (1029/1000*allowance u+1/10000)*jointTerm (F*D) B L := by
    apply (mul_le_mul_iff_right₀ hl).mp
    have hi := mul_le_mul_of_nonneg_right h.data.big hv.le
    unfold jointTerm at hi hw hv ⊢
    unfold S
    norm_num [allowance] at hw ⊢ <;> linarith
  have hh : S ⊆ (S \ exceptions L) ∪ exceptions L := by
    intro x hx
    by_cases he : x ∈ exceptions L
    · exact mem_union_right _ he
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,he⟩)
  have hu := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hh).trans (card_union_le _ _))
  rw [Nat.cast_add] at hu
  change (S.card:ℝ) ≤ _
  linarith [he.2.trans (h.residual he)]

end Stage
end Disc47
