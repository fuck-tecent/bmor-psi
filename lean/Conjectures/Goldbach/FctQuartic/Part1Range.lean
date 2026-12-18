import Mathlib
import Conjectures.Goldbach.FctDivisor
import Conjectures.Goldbach.Fermat1640InfiniteDescentX4MinusY4
-- Adapted from the earlier fct_quartic team workspace, retaining the small exponent proofs.

namespace FctQuarticProof

theorem divisor {k : ℕ} (hk : 5 ≤ k) :
    ∃ n, n ∣ k ∧ (n = 4 ∨ n = 6 ∨ n = 9 ∨ (Nat.Prime n ∧ 5 ≤ n)) := by
  by_cases h : 7 ≤ k
  · obtain ⟨n, hd, _, _, hn⟩ := Conjectures.Goldbach.FctDivisor k h
    rcases hn with ⟨hl, hp⟩ | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨n, hd, .inr (.inr (.inr ⟨hp, by omega⟩))⟩
    · exact ⟨4, dvd_trans (by decide : 4 ∣ 8) hd, .inl rfl⟩
    · exact ⟨9, dvd_trans (by decide : 9 ∣ 9) hd, .inr (.inr (.inl rfl))⟩
    · exact ⟨5, dvd_trans (by decide : 5 ∣ 10) hd, .inr (.inr (.inr (by decide)))⟩
    · exact ⟨4, dvd_trans (by decide : 4 ∣ 12) hd, .inl rfl⟩
    · exact ⟨5, dvd_trans (by decide : 5 ∣ 15) hd, .inr (.inr (.inr (by decide)))⟩
    · exact ⟨5, dvd_trans (by decide : 5 ∣ 25) hd, .inr (.inr (.inr (by decide)))⟩
  · have : k ≤ 6 := by omega
    interval_cases k
    · exact ⟨5, dvd_refl _, .inr (.inr (.inr (by decide)))⟩
    · exact ⟨6, dvd_refl _, .inr (.inl rfl)⟩

theorem four {x y z : ℕ} (hx : 1 < x) (hy : 1 < y) (hz : 1 < z)
    (he : x^2+y^4=z^4 ∨ x^2+z^4=y^4 ∨ y^4+z^4=x^2) : False := by
  rcases he with h | h | h
  · exact Conjectures.Goldbach.Fermat1640InfiniteDescentX4MinusY4 z y x
      (by omega) (by omega) (by omega) (h.symm.trans (Nat.add_comm _ _))
  · exact Conjectures.Goldbach.Fermat1640InfiniteDescentX4MinusY4 y z x
      (by omega) (by omega) (by omega) (h.symm.trans (Nat.add_comm _ _))
  · apply not_fermat_42 (a := (y : ℤ)) (b := (z : ℤ)) (c := (x : ℤ)) (by omega) (by omega)
    exact_mod_cast h

end FctQuarticProof
