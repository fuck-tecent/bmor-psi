import Conjectures.Goldbach.AlpogeResearchOcticBoundary.ORParity
import Conjectures.Goldbach.AlpogeResearchOcticBoundary.ORTiles

namespace Goldbach.Boundary

open scoped Classical
noncomputable section

variable {R : Type*} [CommRing R]

/-- A point from the signed eighth powers lying on the quartic must have
all entries even. Only the residues zero, one and minus one are needed. -/
theorem even_point {x y z w : ℤ} (hx : digit x) (hy : digit y) (hz : digit z)
    (hw : digit w) (hs : x+y+z+w=0) (he : plane x y z w = 0) :
    2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z ∧ 2 ∣ w := by
  rw [plane_sym] at he
  have h := halve_test (quartic_eight he)
  have h₁ := classify hx hy
  have h₂ := classify hz hw
  unfold pairCases at h₁ h₂
  by_contra bad
  have hb : 32 ∣ x+y ∧ 32 ∣ x*y+1 ∧ 32 ∣ z*w+1 := by omega
  exact high_bit hb.1 hb.2.1 hb.2.2 he

theorem even_base {a : ℕ} (h : (2 : ℤ) ∣ (a:ℤ)^8) : 2 ∣ a := by
  have hh : 2 ∣ a^8 := by exact_mod_cast h
  exact Nat.prime_two.dvd_of_dvd_pow hh

theorem no_special {a b c d : ℕ} (prim : Nat.gcd (Nat.gcd a b) (Nat.gcd c d)=1)
    (eq : a^8+b^8=c^8+d^8) :
    ¬special ((a:ℤ)^8) ((b:ℤ)^8) (-(c:ℤ)^8) (-(d:ℤ)^8) := by
  have h : (a:ℤ)^8+(b:ℤ)^8=(c:ℤ)^8+(d:ℤ)^8 := by exact_mod_cast eq
  have ha := digit_eighth a
  have hb := digit_eighth b
  have hc := (digit_eighth c).neg
  have hd := (digit_eighth d).neg
  rintro (he|he|he)
  · obtain ⟨i,j,k,l⟩ := even_point ha hb hc hd (by omega) he
    have hp := Nat.dvd_gcd (Nat.dvd_gcd (even_base i) (even_base j))
      (Nat.dvd_gcd (even_base (dvd_neg.mp k)) (even_base (dvd_neg.mp l)))
    omega
  · obtain ⟨i,k,j,l⟩ := even_point ha hc hb hd (by omega) he
    have hp := Nat.dvd_gcd (Nat.dvd_gcd (even_base i) (even_base j))
      (Nat.dvd_gcd (even_base (dvd_neg.mp k)) (even_base (dvd_neg.mp l)))
    omega
  · obtain ⟨i,l,k,j⟩ := even_point ha hd hc hb (by omega) he
    have hp := Nat.dvd_gcd (Nat.dvd_gcd (even_base i) (even_base j))
      (Nat.dvd_gcd (even_base (dvd_neg.mp k)) (even_base (dvd_neg.mp l)))
    omega

end
end Goldbach.Boundary
