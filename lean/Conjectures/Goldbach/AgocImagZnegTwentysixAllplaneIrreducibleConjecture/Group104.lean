import Mathlib
import Conjectures.Goldbach.AgocImagZnegTwentysixAllplaneIrreducibleConjecture.Rank104
import Conjectures.Goldbach.AgocImagZnegTwentysixAllplaneIrreducibleConjecture.Charge104

open Finset Filter Topology
noncomputable section
namespace Disc104.Fine

open NumberField Mine41 Real FineCert
open scoped Classical nonZeroDivisors

variable {B L M : ℝ} {p I J : Idl} {j : ℕ}

theorem ram_mul : cl ram * cl ram = 1 := by
  rw [← cl_mul ram_nz ram_nz,← sq,ram_sq,cl_span]

theorem ram_inv : (cl ram)⁻¹ = cl ram := inv_eq_of_mul_eq_one_right ram_mul

def Six : Prop := Fintype.card Cl = 6

theorem six_or_small : Six ∨ density ≤ 1/8 := by
  have h0 : 6 ≤ Fintype.card Cl := class_lower
  have h2 : 2 ∣ Fintype.card Cl := by
    have hr : orderOf (cl ram) = 2 :=
      orderOf_eq_prime (by rw [sq,ram_mul]) ram_nonprincipal
    rw [← hr]
    exact orderOf_dvd_card
  by_cases he : Fintype.card Cl = 6
  · exact Or.inl he
  have hh : 8 ≤ classNumber K := show 8 ≤ Fintype.card Cl by omega
  right
  rw [density,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hh)

theorem Six.eq (h : Six) : density = 1/6 := by
  have hh : classNumber K = 6 := h
  rw [density,hh,one_div]
  norm_num

def neutral (a : Bool) : Finset Cl := if a then {1, cl ram} else {1}

theorem neutral_card (a : Bool) : (neutral a).card = hsize a := by
  cases a <;> simp [neutral,hsize,Ne.symm ram_nonprincipal]

theorem neutral_one (a : Bool) : (1 : Cl) ∈ neutral a := by cases a <;> simp [neutral]

theorem neutral_mul (a : Bool) {C D : Cl} (hc : C ∈ neutral a) (hd : D ∈ neutral a) :
    C*D ∈ neutral a := by
  cases a
  · simp [neutral] at hc hd ⊢
    rw [hc,hd,one_mul]
  simp [neutral] at hc hd ⊢
  rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;> simp [ram_mul]

theorem neutral_inv (a : Bool) {C : Cl} (hc : C ∈ neutral a) : C⁻¹ ∈ neutral a := by
  cases a
  · simp [neutral] at hc ⊢
    exact hc
  simp [neutral] at hc ⊢
  rcases hc with rfl|rfl <;> simp [ram_inv]

def partners (a : Bool) (C : Cl) : Finset Cl := (neutral a).image fun E => C*E⁻¹

theorem mem_partners (a : Bool) (C D : Cl) :
    D ∈ partners a C ↔ D⁻¹*C ∈ neutral a := by
  rw [partners,mem_image]
  constructor
  · rintro ⟨E,he,rfl⟩
    rwa [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one]
  intro h
  exact ⟨_,h,by rw [mul_inv_rev,inv_inv,← mul_assoc,mul_inv_cancel,one_mul]⟩

def possible (a : Bool) (C : Cl) := univ \ (neutral a ∪ partners a C)

theorem mem_possible (a : Bool) (C D : Cl) :
    D ∈ possible a C ↔ D ∉ neutral a ∧ D⁻¹*C ∉ neutral a := by
  rw [possible,Finset.mem_sdiff,mem_union,not_or,mem_partners]
  exact and_iff_right (mem_univ _)

theorem possible_card (h : Six) (a : Bool) (C : Cl) :
    ((possible a C).card:ℝ) =
      if C ∈ neutral a then 6-hs a else 6-2*hs a := by
  have ht : (partners a C).card = hsize a := by
    have hi : Set.InjOn (fun E : Cl => C * E⁻¹) (neutral a) := by
      intro E _ D _ h
      simpa only [mul_right_inj,inv_inj] using h
    rw [partners,card_image_of_injOn hi,neutral_card]
  have hb : hsize a ≤ 2 := by cases a <;> decide
  rw [possible,card_sdiff_of_subset (subset_univ _),card_univ,show Fintype.card Cl = 6 from h]
  split
  next hc =>
    have hp : partners a C ⊆ neutral a := by
      intro D hd
      obtain ⟨E,he,rfl⟩ := mem_image.mp hd
      exact neutral_mul a hc (neutral_inv a he)
    rw [union_eq_left.mpr hp,neutral_card,Nat.cast_sub (by omega)]
    simp only [Nat.cast_ofNat,hs]
  next hc =>
    have hd : Disjoint (neutral a) (partners a C) := by
      apply disjoint_left.mpr
      intro D he hf
      have h₁ := neutral_mul a he ((mem_partners _ _ _).mp hf)
      rw [← mul_assoc,mul_inv_cancel,one_mul] at h₁
      exact hc h₁
    rw [card_union_of_disjoint hd,neutral_card,ht,Nat.cast_sub (by omega)]
    push_cast
    unfold hs
    ring

end Disc104.Fine
end
