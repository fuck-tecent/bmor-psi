import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 The Tau Ceti contributors. Extract the index bound for the square subgroup.
https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Algebra/Group/PowMonoidHom.lean
-/

namespace TauCeti

private theorem index_powMonoidHom_range_le_of_closure_eq_top {G : Type*} [CommGroup G]
    {S : Finset G} {n : ℕ} (hn : n ≠ 0) (hS : Subgroup.closure (S : Set G) = ⊤) :
    (powMonoidHom n : G →* G).range.index ≤ n ^ S.card := by
  classical
  set H := (powMonoidHom n : G →* G).range
  have : Group.FG G := Group.fg_iff'.mpr ⟨S.card, S, rfl, hS⟩
  have : Group.FG (G ⧸ H) := Group.fg_of_surjective (QuotientGroup.mk'_surjective H)
  have hpow : ∀ q : G ⧸ H, q ^ n = 1 := fun q =>
    QuotientGroup.induction_on q fun g => by
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      exact ⟨g, by rw [powMonoidHom_apply]⟩
  have hcard : Nat.card (G ⧸ H) ∣ n ^ Group.rank (G ⧸ H) :=
    card_dvd_exponent_pow_rank' (G ⧸ H) hpow
  have hrank : Group.rank (G ⧸ H) ≤ S.card :=
    (Group.rank_le_of_surjective (QuotientGroup.mk' H) (QuotientGroup.mk'_surjective H)).trans
      (Group.rank_le hS)
  calc H.index
      = Nat.card (G ⧸ H) := Subgroup.index_eq_card H
    _ ≤ n ^ Group.rank (G ⧸ H) := Nat.le_of_dvd (pow_pos (Nat.pos_of_ne_zero hn) _) hcard
    _ ≤ n ^ S.card := Nat.pow_le_pow_right (Nat.pos_of_ne_zero hn) hrank

theorem square_eq_range_powMonoidHom {G : Type*} [CommGroup G] :
    Subgroup.square G = (powMonoidHom 2 : G →* G).range := by
  ext g
  rw [Subgroup.mem_square, MonoidHom.mem_range]
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨h, by rw [powMonoidHom_apply, sq]⟩
  · rintro ⟨h, rfl⟩
    exact ⟨h, by rw [powMonoidHom_apply, sq]⟩

theorem index_square_le_of_closure_eq_top {G : Type*} [CommGroup G]
    {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤) :
    (Subgroup.square G).index ≤ 2 ^ S.card := by
  rw [square_eq_range_powMonoidHom]
  exact index_powMonoidHom_range_le_of_closure_eq_top (by norm_num) hS

end TauCeti
