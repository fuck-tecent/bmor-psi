import Conjectures.Goldbach.PrimeMidpointRamseyTriangles.Basic

/-! Local identities on primes in a single residue class modulo six. -/

noncomputable section
namespace PrimeMid

open Finset

namespace Local

variable {X p a b : ℕ} {A : Finset ℕ}

theorem not_dvd_mem (hA : Good X A) (hp : p.Prime) (hpX : p ≤ X) (ha : a ∈ A) :
    ¬p ∣ a := by
  obtain ⟨ha', hax, _⟩ := hA.mem a ha
  intro h
  rcases (Nat.dvd_prime ha').mp h with h | h
  · exact hp.ne_one h
  · exact (lt_of_le_of_lt hpX hax).ne h

theorem small_same (hA : Good X A) (hp : p.Prime) (hs : p ≤ 3) (ha : a ∈ A)
    (hb : b ∈ A) : a % p = b % p := by
  have h23 : p = 2 ∨ p = 3 := by have := hp.two_le; omega
  have hd : p ∣ 6 := by rcases h23 with rfl | rfl <;> decide
  exact Nat.ModEq.of_dvd hd (show a ≡ b [MOD 6] from hA.same a ha b hb)

theorem neq_same (hpa : ¬p ∣ a) (hd : b % p = (2*a) % p) : a % p ≠ b % p := by
  intro he
  have hh : p ∣ 2*a-a := (Nat.modEq_iff_dvd' (by omega : a ≤ 2*a)).mp (he.trans hd)
  exact hpa (by rwa [show 2*a-a=a by omega] at hh)

theorem neq_reverse (hs : 3 < p) (hp : p.Prime) (hpa : ¬p ∣ a)
    (hd : b % p = (2*a) % p) : a % p ≠ (2*b) % p := by
  intro he
  have he' : (2*b) % p = (4*a) % p := by
    rw [show 4*a = 2*(2*a) by omega, Nat.mul_mod 2 b, hd, ← Nat.mul_mod]
  have hh : p ∣ 4*a-a := (Nat.modEq_iff_dvd' (by omega : a ≤ 4*a)).mp (he.trans he')
  rw [show 4*a-a=3*a by omega] at hh
  exact (hp.dvd_mul.mp hh).elim (fun h => (Nat.not_dvd_of_pos_of_lt (by decide) hs) h) hpa

theorem small_V (hA : Good X A) (hp : p.Prime) (hpX : p ≤ X) (hs : p ≤ 3)
    (ha : a ∈ A) (hb : b ∈ A) : V p a b = 1 / ((p : ℝ)-1) := by
  have hd : b % p ≠ (2*a) % p := fun h =>
    neq_same (not_dvd_mem hA hp hpX ha) h (small_same hA hp hs ha hb)
  simp only [V, ite_eq_right hd, mul_zero, sub_zero]

end Local

open Local

theorem local_eq {X : ℕ} {A : Finset ℕ} {p a b : ℕ} (hA : Good X A) (hp : p.Prime)
    (hpX : p ≤ X) (ha : a ∈ A) (hb : b ∈ A) :
    V p a b + U p a b + V p a b * U p a b = K p a b := by
  by_cases hs : p ≤ 3
  · simp [U, K, hs, small_V hA hp hpX hs ha hb]
  have hp' : 3 < (p : ℝ) := by exact_mod_cast (not_le.mp hs)
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h0 : (p : ℝ) ≠ 0 := by linarith
  by_cases hd : b % p = (2*a) % p
  · have hpa := not_dvd_mem hA hp hpX ha
    have hv : V p a b = -1 := by
      rw [V, ite_eq_left hd]
      field_simp
      ring
    rw [hv, K, ite_eq_right hs, ite_eq_right (neq_same hpa hd), ite_eq_left hd,
      ite_eq_right (neq_reverse (not_le.mp hs) hp hpa hd)]
    ring
  · simp only [V, U, K, ite_eq_right hs, ite_eq_right hd, zero_div, mul_zero, sub_zero, add_zero]
    field_simp
    ring

namespace Local

theorem abs_U_le (p a b : ℕ) : |U p a b| ≤ 4 := by
  by_cases hs : p ≤ 3
  · simp [U, hs]
  have h₁ : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have h₂ : 1 / (p : ℝ) ≤ 1 := by rw [div_le_iff₀ (by linarith : (0:ℝ) < p)]; linarith
  have h₃ : 0 ≤ 1 / (p : ℝ) := by positivity
  rw [U, ite_eq_right hs, abs_le]
  split_ifs <;> constructor <;> (try rw [zero_div]) <;> linarith

theorem centered_U {p : ℕ} (hs : 3 < p) (a b : ℕ) :
    U p a b = (1 - 1 / (p:ℝ)) * (2 * C p a b - C p a (2*b)) +
      (1 / (p:ℝ)) * C p (2*a) b := by
  simp only [U, ite_eq_right (not_le.mpr hs), C, show (2*a) % p = b % p ↔ b % p = (2*a) % p from eq_comm]
  ring

theorem centered_K {p : ℕ} (hs : 3 < p) (a b : ℕ) :
    K p a b = 2 * C p a b - C p (2*a) b - C p a (2*b) := by
  simp only [K, ite_eq_right (not_le.mpr hs), C, show (2*a) % p = b % p ↔ b % p = (2*a) % p from eq_comm]
  ring

theorem centered_V {p : ℕ} (hp : p.Prime) (a b : ℕ) :
    V p a b = (-(p:ℝ) / ((p:ℝ)-1)) * C p (2*a) b := by
  have h₂ : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h₁ : (p:ℝ)-1 ≠ 0 := by linarith
  have h₀ : (p:ℝ) ≠ 0 := by linarith
  simp only [V, C, show (2*a) % p = b % p ↔ b % p = (2*a) % p from eq_comm]
  field_simp
  ring

end Local

theorem kp_U_abs (d a b : ℕ) : |kp U d a b| ≤ (4:ℝ)^d.primeFactors.card := by
  rw [kp, Finset.abs_prod, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun p _ => Local.abs_U_le p a b)

end PrimeMid
end
