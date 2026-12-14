import Mathlib

namespace Rough

theorem shift (Y X : ℕ) (hy : 0 < Y) (c s : ℤ) (hs : s = 1 ∨ s = -1)
    (hm : ∀ p ∈ Finset.Ioc X (2*X), Y ≤ 3*(c+s*(p:ℤ)).toNat)
    (q : ℕ) (hq : 0 < q) (cp : Nat.Coprime c.natAbs q) :
    ∃ u : ℕ, u.Coprime q ∧ ∀ p ∈ Finset.Ioc X (2*X),
      (q ∣ (c+s*(p:ℤ)).toNat ↔ p % q = u % q) := by
  let : NeZero q := ⟨hq.ne'⟩
  have hc : IsUnit (c : ZMod q) := by
    have h := (ZMod.isUnit_iff_coprime _ _).mpr cp
    obtain e|e := Int.natAbs_eq c
    · rw [e,Int.cast_natCast]
      exact h
    · rw [e,Int.cast_neg,Int.cast_natCast]
      exact h.neg
  refine ⟨(-(s:ZMod q) * (c:ZMod q)).val,?_,?_⟩
  · rw [← ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val]
    rcases hs with rfl|rfl <;> simpa using hc
  intro p hp
  have h := hm p hp
  have nn : 0 ≤ c+s*(p:ℤ) := by omega
  rw [← Int.natCast_dvd_natCast,Int.toNat_of_nonneg nn,← ZMod.intCast_zmod_eq_zero_iff_dvd,
    ← ZMod.natCast_eq_natCast_iff',ZMod.natCast_zmod_val]
  rcases hs with rfl|rfl
  · simp only [one_mul,Int.cast_add,Int.cast_natCast,Int.cast_one,neg_mul]
    rw [add_comm,add_eq_zero_iff_eq_neg]
  · simp only [neg_mul,one_mul,Int.cast_add,Int.cast_neg,Int.cast_natCast,Int.cast_one,neg_neg]
    rw [← sub_eq_add_neg,sub_eq_zero,eq_comm]

end Rough

