import Conjectures.Goldbach.Anon16Fermat5p7.Part092
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

namespace Fermat57.Septic
variable {R F : Type*} [CommRing R] [CommRing F] {x : R}


def Witness (φ : R →+* F) (t : R) (p : ℕ) : Prop :=
  ∃ z : R, φ z = 0 ∧ z ∣ (p : R) ∧ z ∣ t - (rootOf p : R)

private theorem case2 (φ : R →+* F) (hx : x^7=2)
    (_hp : (2:F)=0) (hr : φ x = 0) : Witness φ x 2 := by
  refine ⟨(x), ?_, ⟨(x^6), ?_⟩, ⟨(1), ?_⟩⟩
  · exact hr

  · rw [Nat.cast_ofNat]
    linear_combination -(1) * hx
  · simp only [rootOf, Nat.cast_zero]
    linear_combination -(0) * hx

private theorem case3 (φ : R →+* F) (hx : x^7=2)
    (hp : (3:F)=0) (hr : φ x = 5) : Witness φ x 3 := by
  refine ⟨(x^2 - 1), ?_, ⟨(x^6 + 2*x^5 + x^4 + 2*x^3 + x^2 + 2*x + 1), ?_⟩, ⟨(-x^6 - 3*x^5 - x^4 - 3*x^3 - x^2 - 3*x - 1), ?_⟩⟩
  · simp only [map_sub, map_pow, map_one, hr]
    linear_combination (8) * hp
  · rw [Nat.cast_ofNat]
    linear_combination -(x + 2) * hx
  · simp only [rootOf, Nat.cast_ofNat]
    linear_combination -(-x - 3) * hx

private theorem case5 (φ : R →+* F) (hx : x^7=2)
    (hp : (5:F)=0) (hr : φ x = 3) : Witness φ x 5 := by
  refine ⟨(-x^2 - 1), ?_, ⟨(x^6 - 2*x^5 - x^4 + 2*x^3 + x^2 - 2*x - 1), ?_⟩, ⟨(-x^6 + x^5 + x^4 - x^3 - x^2 + x + 1), ?_⟩⟩
  · simp only [map_sub, map_pow, map_neg, map_one, hr]
    linear_combination (-2) * hp
  · rw [Nat.cast_ofNat]
    linear_combination -(2 - x) * hx
  · simp only [rootOf, Nat.cast_ofNat]
    linear_combination -(x - 1) * hx

private theorem case7 (φ : R →+* F) (hx : x^7=2)
    (hp : (7:F)=0) (hr : φ x = 2) : Witness φ x 7 := by
  refine ⟨(-x^2 - x - 1), ?_, ⟨(-x^6 - 2*x^5 + 3*x^4 - x^3 - 2*x^2 + 3*x - 1), ?_⟩, ⟨(x^5 - x^4 + x^2 - x), ?_⟩⟩
  · simp only [map_sub, map_pow, map_neg, map_one, hr]
    linear_combination (-1) * hp
  · rw [Nat.cast_ofNat]
    linear_combination -(x + 3) * hx
  · simp only [rootOf, Nat.cast_ofNat]
    linear_combination -(-1) * hx

private theorem case11 (φ : R →+* F) (hx : x^7=2)
    (hp : (11:F)=0) (hr : φ x = 8) : Witness φ x 11 := by
  refine ⟨(x^5 - x^3 + x - 1), ?_, ⟨(4*x^6 - x^5 + 3*x^4 + 2*x^3 + 5*x^2 + 7*x + 1), ?_⟩, ⟨(-3*x^6 + x^5 - 2*x^4 - x^3 - 3*x^2 - 5*x), ?_⟩⟩
  · simp only [map_add, map_sub, map_pow, map_one, hr]
    linear_combination (2933) * hp
  · rw [Nat.cast_ofNat]
    linear_combination -(4*x^4 - x^3 - x^2 + 3*x + 6) * hx
  · simp only [rootOf, Nat.cast_ofNat]
    linear_combination -(-3*x^4 + x^3 + x^2 - 2*x - 4) * hx

private theorem case13 (φ : R →+* F) (hx : x^7=2)
    (hp : (13:F)=0) (hr : φ x = 11) : Witness φ x 13 := by
  refine ⟨(-x^4 + x^2 - 1), ?_, ⟨(x^6 - 2*x^5 + 4*x^4 - 8*x^3 + 3*x^2 - 6*x - 1), ?_⟩, ⟨(-x^6 + 2*x^5 - 4*x^4 + 7*x^3 - 3*x^2 + 5*x + 1), ?_⟩⟩
  · simp only [map_add, map_sub, map_pow, map_neg, map_one, hr]
    linear_combination (-1117) * hp
  · rw [Nat.cast_ofNat]
    linear_combination -(-x^3 + 2*x^2 - 3*x + 6) * hx
  · simp only [rootOf, Nat.cast_ofNat]
    linear_combination -(x^3 - 2*x^2 + 3*x - 5) * hx

private theorem case17 (φ : R →+* F) (hx : x^7=2)
    (hp : (17:F)=0) (hr : φ x = 9) : Witness φ x 17 := by
  refine ⟨(x^4 + 1), ?_, ⟨(-4*x^6 - 2*x^5 - x^4 + 8*x^3 + 4*x^2 + 2*x + 1), ?_⟩, ⟨(2*x^6 + x^5 + x^4 - 4*x^3 - 2*x^2 - x - 1), ?_⟩⟩
  · simp only [map_add, map_pow, map_one, hr]
    linear_combination (386) * hp
  · rw [Nat.cast_ofNat]
    linear_combination -(-4*x^3 - 2*x^2 - x + 8) * hx
  · simp only [rootOf, Nat.cast_ofNat]
    linear_combination -(2*x^3 + x^2 + x - 4) * hx

private theorem case19 (φ : R →+* F) (hx : x^7=2)
    (hp : (19:F)=0) (hr : φ x = 3) : Witness φ x 19 := by
  refine ⟨(x^5 + x^4 + x^3 + x^2 + 1), ?_, ⟨(4*x^6 - 7*x^5 - 2*x^4 + 13*x^3 + x^2 - 16*x + 9), ?_⟩, ⟨(-x^6 + x^5 + x^4 - 2*x^3 - x^2 + 3*x - 1), ?_⟩⟩
  · simp only [map_add, map_pow, map_one, hr]
    linear_combination (19) * hp
  · rw [Nat.cast_ofNat]
    linear_combination -(4*x^4 - 3*x^3 - 5*x^2 + 8*x + 5) * hx
  · simp only [rootOf, Nat.cast_ofNat]
    linear_combination -(-x^4 + x^2 - x - 1) * hx

private theorem case23 (φ : R →+* F) (hx : x^7=2)
    (hp : (23:F)=0) (hr : φ x = 3) : Witness φ x 23 := by
  refine ⟨(-x^3 + x + 1), ?_, ⟨(2*x^6 + 6*x^5 - 5*x^4 + 8*x^3 + x^2 + 3*x + 9), ?_⟩, ⟨(-x^5 + x^4 - x^3 - 1), ?_⟩⟩
  · simp only [map_add, map_pow, map_neg, map_one, hr]
    linear_combination (-1) * hp
  · rw [Nat.cast_ofNat]
    linear_combination -(-2*x^2 - 6*x + 7) * hx
  · simp only [rootOf, Nat.cast_ofNat]
    linear_combination -(x - 1) * hx

private theorem case31 (φ : R →+* F) (hx : x^7=2)
    (hp : (31:F)=0) (hr : φ x = 8) : Witness φ x 31 := by
  refine ⟨(1 - x^5), ?_, ⟨(-4*x^6 - x^5 - 8*x^4 - 2*x^3 - 16*x^2 - 4*x - 1), ?_⟩, ⟨(x^6 + 2*x^4 + 4*x^2 + x), ?_⟩⟩
  · simp only [map_sub, map_pow, map_one, hr]
    linear_combination (-1057) * hp
  · rw [Nat.cast_ofNat]
    linear_combination -(4*x^4 + x^3 + 8*x^2 + 2*x + 16) * hx
  · simp only [rootOf, Nat.cast_ofNat]
    linear_combination -(-x^4 - 2*x^2 - 4) * hx

private theorem case37 (φ : R →+* F) (hx : x^7=2)
    (hp : (37:F)=0) (hr : φ x = 22) : Witness φ x 37 := by
  refine ⟨(x^5 + x^2 + x - 1), ?_, ⟨(5*x^6 - x^5 + 15*x^4 - 3*x^3 + 8*x^2 - 9*x - 13), ?_⟩, ⟨(-3*x^6 + x^5 - 9*x^4 + 2*x^3 - 5*x^2 + 5*x + 8), ?_⟩⟩
  · simp only [map_add, map_sub, map_pow, map_one, hr]
    linear_combination (139301) * hp
  · rw [Nat.cast_ofNat]
    linear_combination -(5*x^4 - x^3 + 15*x^2 + 2*x + 12) * hx
  · simp only [rootOf, Nat.cast_ofNat]
    linear_combination -(-3*x^4 + x^3 - 9*x^2 - x - 7) * hx

private theorem case41 (φ : R →+* F) (hx : x^7=2)
    (hp : (41:F)=0) (hr : φ x = 8) : Witness φ x 41 := by
  refine ⟨(x^5 - x - 1), ?_, ⟨(-11*x^6 - 6*x^5 - 7*x^4 - 15*x^3 + 3*x^2 - 17*x - 13), ?_⟩, ⟨(2*x^6 + x^5 + x^4 + 3*x^3 - x^2 + 3*x + 2), ?_⟩⟩
  · simp only [map_sub, map_pow, map_one, hr]
    linear_combination (799) * hp
  · rw [Nat.cast_ofNat]
    linear_combination -(-11*x^4 - 6*x^3 - 7*x^2 - 15*x + 14) * hx
  · simp only [rootOf, Nat.cast_ofNat]
    linear_combination -(2*x^4 + x^3 + x^2 + 3*x - 3) * hx

private theorem case47 (φ : R →+* F) (hx : x^7=2)
    (hp : (47:F)=0) (hr : φ x = 37) : Witness φ x 47 := by
  refine ⟨(x^5 + x^3 + x^2 + x + 1), ?_, ⟨(8*x^6 + 14*x^5 + x^4 - 10*x^3 + 6*x^2 - 13*x - 11), ?_⟩, ⟨(-6*x^6 - 11*x^5 - x^4 + 8*x^3 - 5*x^2 + 10*x + 9), ?_⟩⟩
  · simp only [map_add, map_pow, map_one, hr]
    linear_combination (1476511) * hp
  · rw [Nat.cast_ofNat]
    linear_combination -(8*x^4 + 14*x^3 + 9*x^2 + 12*x + 29) * hx
  · simp only [rootOf, Nat.cast_ofNat]
    linear_combination -(-6*x^4 - 11*x^3 - 7*x^2 - 9*x - 23) * hx

private theorem case53 (φ : R →+* F) (hx : x^7=2)
    (hp : (53:F)=0) (hr : φ x = 14) : Witness φ x 53 := by
  refine ⟨(x^6 + x + 1), ?_, ⟨(-4*x^6 - 3*x^5 + 11*x^4 - 5*x^3 - 17*x^2 + 27*x + 7), ?_⟩, ⟨(x^6 + x^5 - 3*x^4 + x^3 + 5*x^2 - 7*x - 2), ?_⟩⟩
  · simp only [map_add, map_pow, map_one, hr]
    linear_combination (142067) * hp
  · rw [Nat.cast_ofNat]
    linear_combination -(-4*x^5 - 3*x^4 + 11*x^3 - 5*x^2 - 17*x + 23) * hx
  · simp only [rootOf, Nat.cast_ofNat]
    linear_combination -(x^5 + x^4 - 3*x^3 + x^2 + 5*x - 6) * hx

private theorem case59 (φ : R →+* F) (hx : x^7=2)
    (hp : (59:F)=0) (hr : φ x = 11) : Witness φ x 59 := by
  refine ⟨(x^4 + x^2 - x - 1), ?_, ⟨(2*x^6 + 22*x^5 + 6*x^4 + 7*x^3 + 18*x^2 + 21*x - 5), ?_⟩, ⟨(-4*x^5 - x^4 - x^3 - 3*x^2 - 4*x + 1), ?_⟩⟩
  · simp only [map_add, map_sub, map_pow, map_one, hr]
    linear_combination (250) * hp
  · rw [Nat.cast_ofNat]
    linear_combination -(2*x^3 + 22*x^2 + 8*x + 27) * hx
  · simp only [rootOf, Nat.cast_ofNat]
    linear_combination -(-4*x^2 - x - 5) * hx

private theorem case61 (φ : R →+* F) (hx : x^7=2)
    (hp : (61:F)=0) (hr : φ x = 43) : Witness φ x 61 := by
  refine ⟨(x^2 + x - 1), ?_, ⟨(13*x^6 + 10*x^5 + 3*x^4 + 7*x^3 - 4*x^2 + 11*x - 15), ?_⟩, ⟨(-9*x^6 - 7*x^5 - 2*x^4 - 5*x^3 + 3*x^2 - 8*x + 11), ?_⟩⟩
  · simp only [map_add, map_sub, map_pow, map_one, hr]
    linear_combination (31) * hp
  · rw [Nat.cast_ofNat]
    linear_combination -(13*x + 23) * hx
  · simp only [rootOf, Nat.cast_ofNat]
    linear_combination -(-9*x - 16) * hx

private theorem case67 (φ : R →+* F) (hx : x^7=2)
    (hp : (67:F)=0) (hr : φ x = 13) : Witness φ x 67 := by
  refine ⟨(x^3 + x + 1), ?_, ⟨(10*x^6 - 4*x^5 + 15*x^4 - 6*x^3 - 11*x^2 - 9*x + 17), ?_⟩, ⟨(-2*x^6 + x^5 - 3*x^4 + x^3 + 2*x^2 + 2*x - 3), ?_⟩⟩
  · simp only [map_add, map_pow, map_one, hr]
    linear_combination (33) * hp
  · rw [Nat.cast_ofNat]
    linear_combination -(10*x^2 - 4*x + 25) * hx
  · simp only [rootOf, Nat.cast_ofNat]
    linear_combination -(-2*x^2 + x - 5) * hx

private theorem case73 (φ : R →+* F) (hx : x^7=2)
    (hp : (73:F)=0) (hr : φ x = 16) : Witness φ x 73 := by
  refine ⟨(x^6 + x^3 + 1), ?_, ⟨(8*x^6 - 18*x^5 + 4*x^4 - 9*x^3 + 2*x^2 + 32*x + 1), ?_⟩, ⟨(-2*x^6 + 4*x^5 - x^4 + 2*x^3 - 7*x), ?_⟩⟩
  · simp only [map_add, map_pow, map_one, hr]
    linear_combination (229881) * hp
  · rw [Nat.cast_ofNat]
    linear_combination -(8*x^5 - 18*x^4 + 4*x^3 - x^2 - 16*x + 36) * hx
  · simp only [rootOf, Nat.cast_ofNat]
    linear_combination -(-2*x^5 + 4*x^4 - x^3 + 4*x - 8) * hx

private theorem case79 (φ : R →+* F) (hx : x^7=2)
    (hp : (79:F)=0) (hr : φ x = 13) : Witness φ x 79 := by
  refine ⟨(x^6 + x - 1), ?_, ⟨(6*x^6 - x^5 - 13*x^4 - 11*x^3 + 15*x^2 + 37*x + 7), ?_⟩, ⟨(-x^6 + 2*x^4 + 2*x^3 - 2*x^2 - 6*x - 1), ?_⟩⟩
  · simp only [map_add, map_sub, map_pow, map_one, hr]
    linear_combination (61099) * hp
  · rw [Nat.cast_ofNat]
    linear_combination -(6*x^5 - x^4 - 13*x^3 - 11*x^2 + 15*x + 43) * hx
  · simp only [rootOf, Nat.cast_ofNat]
    linear_combination -(-x^5 + 2*x^3 + 2*x^2 - 2*x - 7) * hx

private theorem case83 (φ : R →+* F) (hx : x^7=2)
    (hp : (83:F)=0) (hr : φ x = 19) : Witness φ x 83 := by
  refine ⟨(x^3 + x^2 + 1), ?_, ⟨(-8*x^6 + 14*x^5 + 17*x^4 - 9*x^3 - 5*x^2 - 12*x + 21), ?_⟩, ⟨(2*x^6 - 3*x^5 - 4*x^4 + 2*x^3 + x^2 + 3*x - 5), ?_⟩⟩
  · simp only [map_add, map_pow, map_one, hr]
    linear_combination (87) * hp
  · rw [Nat.cast_ofNat]
    linear_combination -(-8*x^2 + 6*x + 31) * hx
  · simp only [rootOf, Nat.cast_ofNat]
    linear_combination -(2*x^2 - x - 7) * hx

private theorem case89 (φ : R →+* F) (hx : x^7=2)
    (hp : (89:F)=0) (hr : φ x = 78) : Witness φ x 89 := by
  refine ⟨(x^4 + x^2 - x + 1), ?_, ⟨(-16*x^6 - 2*x^5 + 22*x^4 + 25*x^3 - 8*x^2 - x + 11), ?_⟩, ⟨(14*x^6 + 2*x^5 - 19*x^4 - 22*x^3 + 7*x^2 + x - 10), ?_⟩⟩
  · simp only [map_add, map_sub, map_pow, map_one, hr]
    linear_combination (415967) * hp
  · rw [Nat.cast_ofNat]
    linear_combination -(-16*x^3 - 2*x^2 + 6*x + 39) * hx
  · simp only [rootOf, Nat.cast_ofNat]
    linear_combination -(14*x^3 + 2*x^2 - 5*x - 34) * hx

theorem certificates (φ : R →+* F) (hx : x^7=2) {p : ℕ} (hc : p ∈ candidates)
    (hp : (p:F) = 0) (hr : φ x = rootOf p) :
    Nat.gcd (p^7) (2-(rootOf p : ℤ)^7).natAbs = p ∧ Witness φ x p := by
  simp only [candidates, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl

  · exact ⟨by decide, case2 φ hx (by simpa only [Nat.cast_ofNat] using hp)
      (by simpa only [rootOf, Nat.cast_ofNat, Nat.cast_zero] using hr)⟩
  · exact ⟨by decide, case3 φ hx (by simpa only [Nat.cast_ofNat] using hp)
      (by simpa only [rootOf, Nat.cast_ofNat, Nat.cast_zero] using hr)⟩
  · exact ⟨by decide, case5 φ hx (by simpa only [Nat.cast_ofNat] using hp)
      (by simpa only [rootOf, Nat.cast_ofNat, Nat.cast_zero] using hr)⟩
  · exact ⟨by decide, case7 φ hx (by simpa only [Nat.cast_ofNat] using hp)
      (by simpa only [rootOf, Nat.cast_ofNat, Nat.cast_zero] using hr)⟩
  · exact ⟨by decide, case11 φ hx (by simpa only [Nat.cast_ofNat] using hp)
      (by simpa only [rootOf, Nat.cast_ofNat, Nat.cast_zero] using hr)⟩
  · exact ⟨by decide, case13 φ hx (by simpa only [Nat.cast_ofNat] using hp)
      (by simpa only [rootOf, Nat.cast_ofNat, Nat.cast_zero] using hr)⟩
  · exact ⟨by decide, case17 φ hx (by simpa only [Nat.cast_ofNat] using hp)
      (by simpa only [rootOf, Nat.cast_ofNat, Nat.cast_zero] using hr)⟩
  · exact ⟨by decide, case19 φ hx (by simpa only [Nat.cast_ofNat] using hp)
      (by simpa only [rootOf, Nat.cast_ofNat, Nat.cast_zero] using hr)⟩
  · exact ⟨by decide, case23 φ hx (by simpa only [Nat.cast_ofNat] using hp)
      (by simpa only [rootOf, Nat.cast_ofNat, Nat.cast_zero] using hr)⟩
  · exact ⟨by decide, case31 φ hx (by simpa only [Nat.cast_ofNat] using hp)
      (by simpa only [rootOf, Nat.cast_ofNat, Nat.cast_zero] using hr)⟩
  · exact ⟨by decide, case37 φ hx (by simpa only [Nat.cast_ofNat] using hp)
      (by simpa only [rootOf, Nat.cast_ofNat, Nat.cast_zero] using hr)⟩
  · exact ⟨by decide, case41 φ hx (by simpa only [Nat.cast_ofNat] using hp)
      (by simpa only [rootOf, Nat.cast_ofNat, Nat.cast_zero] using hr)⟩
  · exact ⟨by decide, case47 φ hx (by simpa only [Nat.cast_ofNat] using hp)
      (by simpa only [rootOf, Nat.cast_ofNat, Nat.cast_zero] using hr)⟩
  · exact ⟨by decide, case53 φ hx (by simpa only [Nat.cast_ofNat] using hp)
      (by simpa only [rootOf, Nat.cast_ofNat, Nat.cast_zero] using hr)⟩
  · exact ⟨by decide, case59 φ hx (by simpa only [Nat.cast_ofNat] using hp)
      (by simpa only [rootOf, Nat.cast_ofNat, Nat.cast_zero] using hr)⟩
  · exact ⟨by decide, case61 φ hx (by simpa only [Nat.cast_ofNat] using hp)
      (by simpa only [rootOf, Nat.cast_ofNat, Nat.cast_zero] using hr)⟩
  · exact ⟨by decide, case67 φ hx (by simpa only [Nat.cast_ofNat] using hp)
      (by simpa only [rootOf, Nat.cast_ofNat, Nat.cast_zero] using hr)⟩
  · exact ⟨by decide, case73 φ hx (by simpa only [Nat.cast_ofNat] using hp)
      (by simpa only [rootOf, Nat.cast_ofNat, Nat.cast_zero] using hr)⟩
  · exact ⟨by decide, case79 φ hx (by simpa only [Nat.cast_ofNat] using hp)
      (by simpa only [rootOf, Nat.cast_ofNat, Nat.cast_zero] using hr)⟩
  · exact ⟨by decide, case83 φ hx (by simpa only [Nat.cast_ofNat] using hp)
      (by simpa only [rootOf, Nat.cast_ofNat, Nat.cast_zero] using hr)⟩
  · exact ⟨by decide, case89 φ hx (by simpa only [Nat.cast_ofNat] using hp)
      (by simpa only [rootOf, Nat.cast_ofNat, Nat.cast_zero] using hr)⟩
end Fermat57.Septic
