import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.AuxLocalOrbit

/-! Product coordinates on the new auxiliary modulus. -/

noncomputable section
open Finset
open scoped Classical BigOperators
namespace Five.Aux

theorem GoodWheel.choose_prod {K ε : ℝ} {P dOld B d : ℕ}
    (hw : GoodWheel K ε P dOld B d) (t : ZMod B) :
    ∃ x : ZMod B, (∀ i : Fin d, IsUnit (x - 2^i.val)) ∧
    1 - ε ≤ 𝔼 a : Fin d × Fin d × Fin d,
      if 1/2 ≤ active B d (t-x-2^a.1.val-2^a.2.1.val-2^a.2.2.val) then (1 : ℝ) else 0 := by
  let : NeZero d := ⟨hw.dpos.ne'⟩
  obtain ⟨x, hx, hbad⟩ := hw.choose t
  refine ⟨x, hx, ?_⟩
  have haux (v : ℝ) :
      (if 1/2 ≤ v then (1 : ℝ) else 0) = 1 - (if v < 1/2 then 1 else 0) := by
    split_ifs <;> norm_num <;> linarith
  simp only [← univ_product_univ, expect_product, haux, expect_sub_distrib, Fintype.expect_const]
  exact sub_le_sub_left hbad 1

section Local

variable {p : ℕ} [Fact p.Prime]

abbrev Choices (p : ℕ) [Fact p.Prime] := ↥((orbit p)ᶜ : Finset (ZMod p))

theorem choices_card (hp : p % 8 = 7) :
    Fintype.card (Choices p) = p - orderOf (2 : ZMod p) := by
  unfold Choices
  rw [Fintype.card_coe, card_compl, ZMod.card, orbit_card p hp]

theorem choices_nonempty (hp : p % 8 = 7) (hodd : Odd (orderOf (2 : ZMod p))) :
    Nonempty (Choices p) := by
  apply Fintype.card_pos_iff.mp
  rw [choices_card hp]
  have := order_half hp hodd
  omega

theorem choices_mean {d : ℕ} (hp : p % 8 = 7) (hodd : Odd (orderOf (2 : ZMod p)))
    (t : ZMod p) (j : Fin d) :
    (𝔼 x : Choices p, if x.val = t - (2 : ZMod p)^j.val then (1 : ℝ) else 0) = s p t j := by
  rw [Fintype.expect_eq_sum_div_card, choices_card hp,
    Nat.cast_sub (show orderOf (2 : ZMod p) ≤ p by have := order_half hp hodd; omega), s]
  split
  next h =>
    rw [sum_eq_zero, zero_div]
    intro x _
    apply ite_eq_right
    intro hx
    exact (mem_compl.mp x.property) (hx.symm ▸ h)
  next h =>
    let y : Choices p := ⟨t - (2 : ZMod p)^j.val, mem_compl.mpr h⟩
    rw [sum_eq_single y, ite_eq_left (show y.val = t - 2^j.val from rfl)]
    · exact fun x _ hxy => ite_eq_right fun h => hxy (Subtype.ext h)
    · simp

end Local

section Product

variable {ι : Type} [Fintype ι] {p : ι → ℕ} [∀ i, Fact (p i).Prime]
    {B : ℕ} (e : ZMod B ≃+* ((i : ι) → ZMod (p i)))

def merge (x : ∀ i, Choices (p i)) : ZMod B :=
  e.symm fun i => (x i).val

omit [Fintype ι] in
theorem merge_unit (hp : ∀ i, p i % 8 = 7) (x : ∀ i, Choices (p i)) (j : ℕ) :
    IsUnit (merge e x - 2^j) := by
  rw [← isUnit_map_iff e, Pi.isUnit_iff]
  intro i
  simp only [merge, map_sub, RingEquiv.apply_symm_apply, map_pow, map_ofNat,
    Pi.sub_apply, Pi.pow_apply, Pi.ofNat_apply, isUnit_iff_ne_zero, sub_ne_zero]
  exact fun h => (mem_compl.mp (x i).property) (h.symm ▸ orbit_mem (hp i) j)

theorem merge_indicator (t : ZMod B) (x : ∀ i, Choices (p i)) (j : ℕ) :
    (if IsUnit (t - merge e x - 2^j) then (1 : ℝ) else 0) =
      ∏ i, if (x i).val = e t i - (2 : ZMod (p i))^j then (0 : ℝ) else 1 := by
  have hu : IsUnit (t - merge e x - 2^j) ↔
      ∀ i, (x i).val ≠ e t i - (2 : ZMod (p i))^j := by
    rw [← isUnit_map_iff e, Pi.isUnit_iff]
    simp only [merge, map_sub, RingEquiv.apply_symm_apply, map_pow, map_ofNat,
      Pi.sub_apply, Pi.pow_apply, Pi.ofNat_apply, isUnit_iff_ne_zero, sub_ne_zero]
    exact forall_congr' fun i => not_congr (by rw [sub_eq_iff_eq_add, eq_sub_iff_add_eq, add_comm, eq_comm])
  simp only [hu]
  split
  next h => exact (prod_eq_one (fun i _ => ite_eq_right (h i))).symm
  next h =>
    push Not at h
    obtain ⟨i, hi⟩ := h
    symm
    apply Finset.prod_eq_zero (mem_univ i)
    exact ite_eq_left hi

end Product

end Five.Aux
