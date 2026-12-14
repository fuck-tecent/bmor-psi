import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Size

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.Generators.
Source revision ed5f9ad1fae47b9e47e3f3ddefb47291e498e689.
-/


open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Disc47

open NumberField

instance domR : IsDomain R := Function.Injective.isDomain iso iso.injective

variable {a b c r x : R} {I J : Idl}

theorem prin_mul (a b : R) : prin (a*b) = prin a * prin b := by
  rw [prin,prin,prin,map_mul,Ideal.span_singleton_mul_span_singleton]

theorem prin_neg (a : R) : prin (-a) = prin a := by
  rw [prin,prin,map_neg,Ideal.span_singleton_neg]

theorem prin_nz (h : a ≠ 0) : prin a ≠ 0 := by
  rw [ne_eq,prin,Ideal.zero_eq_bot,Ideal.span_singleton_eq_bot]
  exact (map_ne_zero_iff iso iso.injective).mpr h

theorem prin_zero : prin 0 = 0 := by simp [prin]

theorem ne_of_prin (h : prin a ≠ 0) : a ≠ 0 := by rintro rfl;exact h prin_zero

theorem prin_unit (a : R) : prin a = 1 ↔ IsUnit a := by
  rw [prin,Ideal.one_eq_top,Ideal.span_singleton_eq_top,isUnit_map_iff]

theorem prin_dvd : prin a ∣ prin b ↔ a ∣ b := by
  rw [prin,prin,Ideal.span_singleton_dvd_span_singleton_iff_dvd]
  refine ⟨fun h => ?_,fun h => map_dvd iso h⟩
  simpa only [RingEquiv.symm_apply_apply] using map_dvd iso.symm h

theorem units {x : R} (h : IsUnit x) : x = 1 ∨ x = -1 := by
  have hn := norm_prin x
  rw [(prin_unit x).mpr h,map_one] at hn
  norm_num at hn
  have hi : x.im = 0 := norm_small (by rw [(prin_unit x).mpr h,map_one];decide)
  have hr : x.re = 1 ∨ x.re = -1 := by
    rw [hi] at hn
    exact eq_or_eq_neg_of_sq_eq_sq _ _ (by nlinarith)
  rcases hr with e|e
  · exact Or.inl (QuadraticAlgebra.ext e hi)
  · exact Or.inr (QuadraticAlgebra.ext e hi)

theorem pair_sign (h : prin a = prin b) : b = a ∨ b = -a := by
  obtain ⟨u,rfl⟩ := dvd_dvd_iff_associated.mp
    (show a ∣ b ∧ b ∣ a from ⟨prin_dvd.mp h.dvd,prin_dvd.mp h.symm.dvd⟩)
  rcases units u.isUnit with he|he
  · left;rw [he,mul_one]
  · right;rw [he,mul_neg_one]

def hasGen (I : Idl) := ∃ a : R, prin a = I

def chosen (I : Idl) : R := if h : hasGen I then Classical.choose h else 0

theorem chosen_eq (h : hasGen I) : prin (chosen I) = I := by
  rw [chosen,dite_eq_left h]
  exact Classical.choose_spec h

def gens (I : Idl) : Finset R := if hasGen I then {chosen I, -chosen I} else ∅

theorem mem_gens : a ∈ gens I ↔ prin a = I := by
  rw [gens]
  by_cases h : hasGen I
  · rw [ite_eq_left h,mem_insert,mem_singleton]
    exact ⟨fun e => e.elim (fun he => he ▸ chosen_eq h)
      (fun he => by rw [he,prin_neg,chosen_eq h]),fun e => pair_sign ((chosen_eq h).trans e.symm)⟩
  rw [ite_eq_right h]
  exact iff_of_false (notMem_empty _) fun e => h ⟨_,e⟩

theorem gens_card (I : Idl) : (gens I).card ≤ 2 := by
  rw [gens]
  split
  · exact (card_insert_le ..).trans (by simp)
  simp

theorem gens_equiv (h : prin x * I = prin c * J) (hc : c ≠ 0)
    (ha : a ∈ gens I) : ∃ b ∈ gens J, x*a = c*b := by
  have he : prin (x*a) = prin c * J := by rw [prin_mul,mem_gens.mp ha,h]
  obtain ⟨b,hb⟩ := prin_dvd.mp (show prin c ∣ prin (x*a) from ⟨_,he⟩)
  rw [hb,prin_mul] at he
  exact ⟨b,mem_gens.mpr (mul_left_cancel₀ (prin_nz hc) he),hb⟩

theorem gens_swap (h : prin x * I = prin c * J) (hx : x ≠ 0) (hc : c ≠ 0)
    (f g : R → ℝ) (hf : ∀ a ∈ gens I, ∀ b ∈ gens J, x*a = c*b → f a = g b) :
    ∑ a ∈ gens I, f a = ∑ b ∈ gens J, g b := by
  choose v hv he using fun a ha => gens_equiv h hc (a:=a) ha
  refine sum_bij v hv ?_ ?_ (fun a ha => hf a ha _ (hv a ha) (he a ha))
  · intro a ha b hb h'
    apply mul_left_cancel₀ hx
    rw [he a ha,he b hb,h']
  · intro b hb
    obtain ⟨a,ha,e⟩ := gens_equiv h.symm hx hb
    exact ⟨a,ha,mul_left_cancel₀ hc ((he a ha).symm.trans e.symm)⟩

theorem prin_diff (I : Idl) (x y : R) :
    red I x = red I y ↔ I ∣ prin (x-y) := by
  rw [← red_iff_dvd,map_sub, sub_eq_zero]

theorem coords_bound (a : R) {m : ℝ} (hm : 0 ≤ m) (h : 2*mass (prin a) ≤ m^2) :
    |(a.re:ℝ)| ≤ m ∧ |(a.im:ℝ)| ≤ m := by
  rw [mass,norm_cast] at h
  constructor <;> apply le_of_sq_le_sq _ hm <;> rw [sq_abs] <;>
    nlinarith [sq_nonneg ((a.re:ℝ)+a.im),sq_nonneg (a.im:ℝ),sq_nonneg (a.re:ℝ)]

end Disc47
