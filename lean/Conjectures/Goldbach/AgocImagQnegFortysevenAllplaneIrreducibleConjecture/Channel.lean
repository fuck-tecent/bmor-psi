import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Bridge
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYRayGeneratorUniform

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.Channel.
Source revision ed5f9ad1fae47b9e47e3f3ddefb47291e498e689.
-/


open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Disc47

open scoped nonZeroDivisors
open MaynardFiniteRay NumberField

/-- A congruence class whose fixed ideal factor is F. -/
structure Channel (F D : Idl) (r : R) : Prop where
  fixed : F ≠ 0
  modulus : D ≠ 0
  common : F ∣ prin r
  exactness : ∀ p : Idl, Prime p → p ∣ D → ¬ F * p ∣ prin r
  distinguish : ¬ D ∣ prin 2

namespace Channel

variable {F D M E Q I J : Idl} {r x y a b c z : R}

theorem full (h : Channel F D r) : F*D ≠ 0 := mul_ne_zero h.fixed h.modulus

theorem lift (h : Channel F D r) (hQ : Q ≠ 0)
    (he : red (F*D) a = red (F*D) r) (ha : IsUnit (red Q a)) :
    Channel F (D * Q) a := by
  have lift_dvd (T : Idl) (ht : T ∣ F*D) : T ∣ prin a ↔ T ∣ prin r := by
    rw [← red_iff_dvd,← red_iff_dvd,red_lower (Ideal.dvd_iff_le.mp ht) he]
  refine ⟨h.fixed,mul_ne_zero h.modulus hQ,(lift_dvd F (dvd_mul_right ..)).mpr h.common,
    ?_,fun e => h.distinguish ((dvd_mul_right ..).trans e)⟩
  intro p hp hd hv
  rcases hp.dvd_or_dvd hd with h₁|h₂
  · exact h.exactness _ hp h₁ ((lift_dvd (F*p) (mul_dvd_mul_left _ h₁)).mp hv)
  · exact hp.not_isUnit ((unit_red.mp ha).isUnit_of_dvd' ((dvd_mul_left p F).trans hv) h₂)

theorem multiplier (h : Channel F D r) :
    ∃ E : Idl, ∃ x c : R, x ≠ 0 ∧ c ≠ 0 ∧ E ≠ 0 ∧ IsCoprime E (F*D) ∧
      prin x * F = prin c * E := by
  obtain ⟨E,hE,hc⟩ := ClassGroup.exists_mk0_eq_and_isCoprime (cl F) h.full
  have he := nonZeroDivisors.coe_ne_zero E
  have hec : cl E.val = cl F := (cl_eq he).trans hE
  obtain ⟨J,hj,hm,_,hv⟩ := complement h.fixed
  have h₁ : cl (E.val*J) = 1 := by rw [cl_mul he hj,hec,hv]
  obtain ⟨x,hx⟩ := (cl_principal (mul_ne_zero he hj)).mp h₁
  have hy : F*J = prin F.absNorm := by rw [prin,map_natCast];exact hm
  refine ⟨E,x,F.absNorm,ne_of_prin (hx.symm.trans_ne (mul_ne_zero he hj)),
    ne_of_prin (hy.symm.trans_ne (mul_ne_zero h.fixed hj)),he,hc,?_⟩
  rw [← hx,← hy]
  ring

theorem transport (he : IsCoprime E (F*D)) (hf : F ≠ 0) (hc : c ≠ 0)
    (ht : prin x * F = prin c * E) (ha : x*a = c*b) (hr : x*r = c*y) :
    red (F*D) a = red (F*D) r ↔ red D b = red D y := by
  have hd : x*(a-r) = c*(b-y) := by rw [mul_sub,ha,hr,mul_sub]
  have hu : prin x * prin (a-r) = prin c * prin (b-y) := by rw [← prin_mul,hd,prin_mul]
  rw [prin_diff,prin_diff,← mul_dvd_mul_iff_left (prin_nz hc) (b:=D),
    ← hu, ← mul_dvd_mul_iff_left (b:=prin c * D) hf, ← mul_assoc F (prin x), mul_comm F (prin x),ht,
    ← mul_assoc F (prin c), mul_comm F (prin c), mul_assoc (prin c),mul_assoc (prin c),
    mul_dvd_mul_iff_left (prin_nz hc)]
  exact ⟨fun e => e.mul_left _,he.symm.dvd_of_dvd_mul_left⟩

theorem quotient (h : Channel F D r) :
    ∃ M : Idl, prin r = F * M ∧ IsCoprime M D := by
  obtain ⟨M,he⟩ := h.common
  refine ⟨M,he,IsCoprime.symm (coprime_test h.modulus ?_)⟩
  intro p hp hd hv
  apply h.exactness p hp hd
  rw [he]
  exact mul_dvd_mul_left _ hv

theorem unique (hd : ¬ D ∣ prin 2) (hy : IsUnit (red D y))
    (ha : red D a = red D y) (hb : red D b = red D y) (he : prin a = prin b) : a = b := by
  rcases pair_sign he with hu|hu
  · exact hu.symm
  apply False.elim
  apply hd
  rw [← red_iff_dvd]
  apply hy.mul_left_cancel
  rw [hu,map_neg,ha] at hb
  rw [mul_zero,map_ofNat,mul_two,← neg_eq_iff_add_eq_zero]
  exact hb

end Channel
end Disc47
