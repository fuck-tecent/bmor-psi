import Conjectures.Goldbach.FnsTwistsAtTwo.LocalModels

namespace Conjectures.Goldbach.FnsTwistsAtTwoAux

/-- The unit twist with split or nonsplit multiplicative reduction. -/
def nodalTwist (a : ℤ) : ℤ := if a % 4 = 1 then 1 else -1

/-- The even twist with good reduction when four divides b. -/
def goodTwist (a : ℤ) : ℤ := -2 * nodalTwist a

def GoodTwistSign (a d : ℤ) : Prop :=
  (a % 4 = 1 ∧ (d = -2 ∨ d = 6)) ∨ (a % 4 = 3 ∧ (d = 2 ∨ d = -6))

def NodalTwistSign (a d : ℤ) : Prop :=
  (a % 4 = 1 ∧ (d = 1 ∨ d = -3)) ∨ (a % 4 = 3 ∧ (d = -1 ∨ d = 3))

theorem nodalTwist_properties {a : ℤ} (ha : a % 2 = 1) :
    nodalTwist a ∣ 6 ∧ nodalTwist a % 2 = 1 ∧ ((nodalTwist a) ^ 3 * a) % 4 = 1 := by
  have hea : a % 4 = 1 ∨ a % 4 = 3 := by omega
  rcases hea with ea | ea
  · norm_num [nodalTwist, ea]
  · norm_num [nodalTwist, ea]
    omega

theorem goodTwist_properties {a : ℤ} (ha : a % 2 = 1) :
    goodTwist a ∣ 6 ∧ GoodTwistSign a (goodTwist a) := by
  have hea : a % 4 = 1 ∨ a % 4 = 3 := by omega
  rcases hea with ea | ea <;> norm_num [goodTwist, nodalTwist, GoodTwistSign, ea]

theorem nodal_wrong_squareClass {a d : ℤ} (ha : a % 2 = 1) (hd : d ∣ 6)
    (hwrong : ¬ NodalTwistSign a d) :
    (d * nodalTwist a) % 4 = 2 ∨ (d * nodalTwist a) % 4 = 3 := by
  have hea : a % 4 = 1 ∨ a % 4 = 3 := by omega
  rcases hea with ea | ea <;>
    rcases twist_divisors hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [NodalTwistSign, ea] at hwrong <;> norm_num [nodalTwist, ea]

/-- The wrong good-reduction twist ratio has the square class of an integer
congruent to two or three modulo four. -/
theorem good_wrong_squareClass {a d : ℤ} (ha : a % 2 = 1) (hd : d ∣ 6)
    (hwrong : ¬ GoodTwistSign a d) :
    ∃ q t : ℤ, t ≠ 0 ∧ (q % 4 = 2 ∨ q % 4 = 3) ∧ q * goodTwist a = t ^ 2 * d := by
  have hea : a % 4 = 1 ∨ a % 4 = 3 := by omega
  rcases hea with ea | ea <;>
    rcases twist_divisors hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [GoodTwistSign, ea] at hwrong <;> norm_num [goodTwist, nodalTwist, ea]
  all_goals first
    | exact ⟨-2, 2, by decide, by decide, by decide⟩
    | exact ⟨2, 2, by decide, by decide, by decide⟩
    | exact ⟨-6, 2, by decide, by decide, by decide⟩
    | exact ⟨6, 2, by decide, by decide, by decide⟩
    | exact ⟨-1, 1, by decide, by decide, by decide⟩
    | exact ⟨3, 1, by decide, by decide, by decide⟩

theorem parity_of_odd_sum {a b : ℤ} (h : Odd (a ^ 2 + b ^ 3)) :
    (a % 2 = 0 ∧ b % 2 = 1) ∨ (a % 2 = 1 ∧ b % 2 = 0) := by
  have hh : (a ^ 2 + b ^ 3) % 2 = 1 := Int.odd_iff.mp h
  have he := (Int.ModEq.pow 2 (Int.mod_modEq a 2)).add (Int.ModEq.pow 3 (Int.mod_modEq b 2))
  change ((a % 2) ^ 2 + (b % 2) ^ 3) % 2 = (a ^ 2 + b ^ 3) % 2 at he
  rw [hh] at he
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    norm_num [ha, hb] at he <;> simp [ha, hb]

theorem odd_sum_of_odd_c {a b c : ℤ} {p : ℕ} (he : a ^ 2 + b ^ 3 = c ^ p) (hc : c % 2 = 1) :
    Odd (a ^ 2 + b ^ 3) := by
  rw [he]
  exact (Int.odd_iff.mpr hc).pow

end Conjectures.Goldbach.FnsTwistsAtTwoAux
