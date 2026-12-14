import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.BadSide

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.Presieve.
Source revision ed5f9ad1fae47b9e47e3f3ddefb47291e498e689.
-/


open Finset Filter Topology
noncomputable section
namespace Disc47

open NumberField
open scoped Classical nonZeroDivisors

variable {F : Idl}

theorem ram_lift (hf : Prime F) (hn : F.absNorm = 2) : ∃ r : R, red F r = 0 ∧ red (F^2) r ≠ 0 := by
  have h : ¬ F ≤ F^2 := by
    intro he
    have hx := norm_le_of_dvd (Ideal.dvd_iff_le.mpr he) hf.ne_zero
    rw [map_pow,hn] at hx
    norm_num at hx
  by_contra! h'
  apply h
  intro a ha
  obtain ⟨r,rfl⟩ := iso.surjective a
  exact (red_zero _ _).mp (h' r ((red_zero _ _).mpr ha))

theorem ram_choice (hf : Prime F) (hn : F.absNorm = 2) (z : R) :
    ∃ w : O ⧸ F^2, ∀ a : R, red (F^2) a = w →
      ¬ F^2 ∣ prin a ∧ ¬ F ∣ prin (z-a) := by
  obtain ⟨r,hr,hr2⟩ : ∃ r : R, red F z ≠ red F r ∧ red (F^2) r ≠ 0 := by
    by_cases hz : red F z = 0
    · have hne : red F 1 ≠ 0 := by
        rw [ne_eq,red_zero,map_one]
        exact (Ideal.ne_top_iff_one F).mp (max_prime hf).ne_top
      refine ⟨1,by rw [hz];exact hne.symm, fun he => hne ?_⟩
      rw [← map_zero (red (F^2))] at he
      simpa only [map_zero] using red_lower (Ideal.pow_le_self (by decide : 2 ≠ 0)) he
    obtain ⟨r,hr,hs⟩ := ram_lift hf hn
    exact ⟨r,by rw [hr];exact hz,hs⟩
  refine ⟨red (F^2) r,fun a ha => ?_⟩
  rw [← red_iff_dvd,← red_iff_dvd,map_sub,sub_eq_zero,ha,
    red_lower (Ideal.pow_le_self (by decide : 2 ≠ 0)) ha]
  exact ⟨hr2,hr⟩

theorem free_choice (z : R) {I : Idl} (h : 2 < I.absNorm) :
    ∃ r : O ⧸ I, r ≠ 0 ∧ red I z ≠ r := by
  let := red_finite (I := I) (nonzero_of_norm (by omega))
  let := Fintype.ofFinite (O ⧸ I)
  by_contra! he
  have hs : univ ⊆ ({0,red I z} : Finset (O ⧸ I)) := by
    intro a _
    simp only [mem_insert,mem_singleton]
    exact or_iff_not_imp_left.mpr (fun ha => (he a ha).symm)
  have hc := (card_le_card hs).trans (card_insert_le _ _)
  rw [card_univ,← Nat.card_eq_fintype_card,red_card,card_singleton] at hc
  omega


def modulus (s : Finset Idl) := (ram^2 * other^2) * ∏ p ∈ s, p

variable {s : Finset Idl}

theorem modulus_nz (hs : ∀ p ∈ s, Prime p ∧ p ≠ ram ∧ p ≠ other) : modulus s ≠ 0 :=
  mul_ne_zero (mul_ne_zero (pow_ne_zero _ ram_nz) (pow_ne_zero _ other_prime.ne_zero)) (prod_ne_zero_iff.mpr fun p hp => (hs p hp).1.ne_zero)

theorem modulus_coprime (hs : ∀ p ∈ s, Prime p ∧ p ≠ ram ∧ p ≠ other) {q : Idl}
    (hq : Prime q) (hne : q ≠ ram) (hno : q ≠ other) (hh : q ∉ s) : IsCoprime (modulus s) q :=
  ((coprime_distinct ram_prime hq hne.symm).pow_left.mul_left
    (coprime_distinct other_prime hq hno.symm).pow_left).mul_left
    (IsCoprime.prod_left fun p hp =>
      coprime_distinct (hs p hp).1 hq (by rintro rfl;exact hh hp))

theorem presieve (z : R) (hs : ∀ p ∈ s, Prime p ∧ p ≠ ram ∧ p ≠ other) :
    ∃ r : O ⧸ modulus s, ∀ a : R, red (modulus s) a = r →
      ((¬ ram^2 ∣ prin a) ∧ (¬ ram ∣ prin (z-a))) ∧
      ((¬ other^2 ∣ prin (z-a)) ∧ (¬ other ∣ prin a)) ∧
      ∀ p ∈ s, (¬ p ∣ prin a) ∧ (¬ p ∣ prin (z-a)) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [show modulus ∅ = ram^2 * other^2 by rw [modulus,prod_empty,mul_one]]
    obtain ⟨u,hu⟩ := ram_choice ram_prime ram_norm z
    obtain ⟨v,hv⟩ := ram_choice other_prime other_norm z
    obtain ⟨w,hw⟩ := crt (I:=ram^2) (J:=other^2)
      (coprime_distinct ram_prime other_prime ram_ne).pow_left.pow_right
      u (red (other^2) z - v)
    refine ⟨w,fun a ha => ?_⟩
    obtain ⟨h₁,h₂⟩ := (hw a).mp ha
    have h₃ := hv (z-a) (by rw [map_sub,h₂,sub_sub_cancel])
    rw [sub_sub_cancel] at h₃
    exact ⟨hu a h₁,h₃,by simp⟩
  | @insert p s hn ih =>
    obtain ⟨hp,hne,hno⟩ := hs p (mem_insert_self _ _)
    have ht : ∀ q ∈ s, Prime q ∧ q ≠ ram ∧ q ≠ other := fun q hq => hs q (mem_insert_of_mem hq)
    obtain ⟨r,hr⟩ := ih ht
    obtain ⟨u,hu,hu'⟩ := free_choice z (norm_large hp hne hno)
    obtain ⟨w,hw⟩ := crt (modulus_coprime ht hp hne hno hn) r u
    rw [show modulus (insert p s) = modulus s * p by
      rw [modulus,modulus,prod_insert hn,mul_comm p,← mul_assoc]]
    refine ⟨w,fun a ha => ?_⟩
    obtain ⟨h₁,h₂⟩ := (hw a).mp ha
    obtain ⟨h₃,h₄,h₅⟩ := hr a h₁
    refine ⟨h₃,h₄,fun q hq => ?_⟩
    rcases mem_insert.mp hq with rfl|h
    · rw [← red_iff_dvd,← red_iff_dvd,map_sub,sub_eq_zero,h₂]
      exact ⟨hu,hu'⟩
    exact h₅ q h

end Disc47
end
