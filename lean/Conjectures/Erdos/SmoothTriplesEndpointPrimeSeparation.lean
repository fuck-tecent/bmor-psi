import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith

theorem Conjectures.Erdos.SmoothTriplesEndpointPrimeSeparation : (by
  classical
  exact
    ∀ (p d N q r ℓ : ℕ), N < p^2 → 2 ≤ d → 0 < q → q < r →
    p*d*r ≤ N → ℓ.Prime → N < ℓ^2 →
    let ends := fun t : ℕ => (p*d*t-1) * (p*d*t+1)
    ¬ ℓ ∣ Nat.gcd (ends q) (ends r)) := by
  intro p d N q r ℓ hN hd hq hqr hpd hp hℓ
  dsimp only
  intro h
  have hpos : 0 < p := by
    by_contra! hh
    have : p = 0 := by omega
    simp [this] at hN
  have dr : d*r < p := by
    apply Nat.lt_of_mul_lt_mul_left (a := p)
    nlinarith
  have lt : d*r < ℓ := by
    by_contra! bad
    have k := Nat.mul_le_mul bad (le_trans bad (le_of_lt dr))
    nlinarith
  have rs : r+q < ℓ := by nlinarith
  have pq : 1 ≤ p*d*q := Nat.mul_pos (Nat.mul_pos hpos (by omega)) hq
  have pr : 1 ≤ p*d*r := Nat.mul_pos (Nat.mul_pos hpos (by omega)) (by omega)
  have h1 := hp.dvd_mul.mp (dvd_trans h (Nat.gcd_dvd_left _ _))
  have h2 := hp.dvd_mul.mp (dvd_trans h (Nat.gcd_dvd_right _ _))
  have a : ℓ ∣ p*d*q*r-r ∨ ℓ ∣ p*d*q*r+r := by
    rcases h1 with u|u
    · left
      simpa only [Nat.sub_mul,one_mul] using dvd_mul_of_dvd_left u r
    · right
      simpa only [Nat.add_mul,one_mul] using dvd_mul_of_dvd_left u r
  have b : ℓ ∣ p*d*q*r-q ∨ ℓ ∣ p*d*q*r+q := by
    rcases h2 with u|u
    · left
      simpa only [Nat.sub_mul,one_mul,mul_right_comm (p*d) r q] using dvd_mul_of_dvd_left u q
    · right
      simpa only [Nat.add_mul,one_mul,mul_right_comm (p*d) r q] using dvd_mul_of_dvd_left u q
  have big : r ≤ p*d*q*r := by simpa using Nat.mul_le_mul_right r pq
  have na : ¬ ℓ ∣ r-q := fun hdiv => by
    have := Nat.le_of_dvd (by omega : 0 < r-q) hdiv
    omega
  have nb : ¬ ℓ ∣ r+q := fun hdiv => by
    have := Nat.le_of_dvd (by omega : 0 < r+q) hdiv
    omega
  rcases a with a|a <;> rcases b with b|b
  · exact na (by convert Nat.dvd_sub b a using 1; omega)
  · exact nb (by convert Nat.dvd_sub b a using 1; omega)
  · exact nb (by convert Nat.dvd_sub a b using 1; omega)
  · exact na (by convert Nat.dvd_sub a b using 1; omega)
