import Conjectures.Erdos.Oai14Catalan.CtSieve

namespace CatalanCubes

theorem absurd_common {a b p : ℕ} (co : a.Coprime b) (pr : p.Prime)
    (ha : p ∣ a) (hb : p ∣ b) : False := by
  have h := Nat.dvd_gcd ha hb
  rw [co.gcd_eq_one] at h
  exact pr.not_dvd_one h

theorem take_power {a b c n : ℕ} (co : a.Coprime b) (eq : a*b = c^n) :
    ∃ d : ℕ, a = d^n := by
  apply exists_eq_pow_of_mul_eq_pow ?_ eq
  change IsUnit (Nat.gcd a b)
  rw [co.gcd_eq_one]
  exact isUnit_one

theorem split_left {a b c : ℕ} (co : a.Coprime b)
    (eq : a*b = 3*c^4) (db : 3 ∣ b) :
    ∃ d e : ℕ, a = d^4 ∧ b = 3*e^4 ∧ c = d*e := by
  obtain ⟨t, ht⟩ := db
  have hn : a*t = c^4 := by
    rw [ht, ← mul_assoc, mul_comm a 3, mul_assoc] at eq
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) eq
  have ct : a.Coprime t := by
    apply Nat.coprime_of_dvd
    intro p hp ha hpt
    exact absurd_common co hp ha (dvd_trans hpt (by rw [ht]; exact dvd_mul_left t 3))
  obtain ⟨d,hd⟩ := take_power ct hn
  obtain ⟨e,he⟩ := take_power ct.symm ((mul_comm _ _).trans hn)
  refine ⟨d,e,hd, by rw [ht, he], ?_⟩
  rw [hd, he, ← mul_pow] at hn
  exact Nat.pow_left_injective (by decide : 4 ≠ 0) hn.symm


theorem split_power {a b c : ℕ} (co : a.Coprime b)
    (eq : a*b = 3*c^4) :
    ∃ d e : ℕ, (a = d^4 ∧ b = 3*e^4 ∨ b = d^4 ∧ a = 3*e^4) ∧ c = d*e := by
  have dv : 3 ∣ a*b := by rw [eq]; exact dvd_mul_right _ _
  rcases Nat.prime_three.dvd_mul.mp dv with da|db
  · obtain ⟨d,e,h1,h2,h3⟩ := split_left co.symm ((mul_comm _ _).trans eq) da
    exact ⟨d,e,Or.inr ⟨h1,h2⟩,h3⟩
  · obtain ⟨d,e,h1,h2,h3⟩ := split_left co eq db
    exact ⟨d,e,Or.inl ⟨h1,h2⟩,h3⟩

theorem int_factors {u v : ℤ} {c : ℕ} (hc : 0 < c) (hu : 0 < u)
    (hw : u^2-v^2 = 12*(c:ℤ)^4) :
    ∃ a b : ℕ, u = a+b ∧ v = (a:ℤ)-b ∧ a*b = 3*c^4 := by
  have sq : ∀ w : ℤ, w^2 % 2 = w % 2 := by
    intro w
    rw [sq, Int.mul_emod]
    have hm : w % 2 = 0 ∨ w % 2 = 1 := by omega
    rcases hm with h|h <;> rw [h] <;> decide
  have even : u % 2 = v % 2 := by
    have h : u^2 = v^2 + 2*(6*(c:ℤ)^4) := by linarith
    rw [← sq, ← sq v, h]
    omega
  have hbig : v^2 < u^2 := by
    have pp : 0 < 12*(c:ℤ)^4 := by positivity
    linarith
  have left : 0 < u+v := by
    by_contra! h
    nlinarith
  have right : 0 < u-v := by
    by_contra! h
    nlinarith
  let a := ((u+v)/2).toNat
  let b := ((u-v)/2).toNat
  have h1 : u = (a:ℤ)+b := by dsimp [a,b]; omega
  have h2 : v = (a:ℤ)-b := by dsimp [a,b]; omega
  refine ⟨a,b,h1,h2,?_⟩
  rw [h1,h2] at hw
  have q : (a:ℤ)*b = 3*(c:ℤ)^4 := by nlinarith [hw]
  exact_mod_cast q


theorem pair_coprime {a b c d : ℕ} (co : d.Coprime c) (nd : ¬3 ∣ d)
    (eq : a*b = 3*c^4) {k r : ℤ}
    (h : (a:ℤ) + k*b = (d:ℤ)^2 + 3*r*c^2) : a.Coprime b := by
  apply Nat.coprime_of_dvd
  intro p pr pa pb
  have pa' : (p:ℤ) ∣ a := by exact_mod_cast pa
  have pb' : (p:ℤ) ∣ b := by exact_mod_cast pb
  have pcm : p ∣ 3*c^4 := eq ▸ dvd_mul_of_dvd_left pa b
  have pc : p ∣ 3*c^2 := by
    rcases pr.dvd_mul.mp pcm with h3|hc
    · exact dvd_mul_of_dvd_left h3 _
    · exact dvd_mul_of_dvd_right (dvd_pow (pr.dvd_of_dvd_pow hc) (by decide : 2 ≠ 0)) _
  have pc' : (p:ℤ) ∣ 3*(c:ℤ)^2 := by exact_mod_cast pc
  have pd' : (p:ℤ) ∣ (d:ℤ)^2 := by
    rw [show (d:ℤ)^2 = (a:ℤ)+k*b-3*c^2*r by rw [h]; ring]
    exact dvd_sub (dvd_add pa' (dvd_mul_of_dvd_right pb' k)) (dvd_mul_of_dvd_left pc' _)
  have pd : p ∣ d := pr.dvd_of_dvd_pow (by exact_mod_cast pd' : p ∣ d^2)
  rcases pr.dvd_mul.mp pcm with h3|hc
  · have ep : p = 3 := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp h3
    exact nd (ep ▸ pd)
  · exact absurd_common co pr pd (pr.dvd_of_dvd_pow hc)

theorem prime_three_sq {a : ℕ} (nd : ¬ 3 ∣ a) :
    (a:ℤ)^2 % 3 = 1 := by
  have h : ¬ (3:ℤ) ∣ a := by exact_mod_cast nd
  rw [sq, Int.mul_emod]
  have hm : (a:ℤ) % 3 = 1 ∨ (a:ℤ) % 3 = 2 := by omega
  rcases hm with h|h <;> rw [h] <;> decide

theorem not_other {d e : ℕ} (nd : ¬3 ∣ d) {k : ℤ}
    (eq : (d:ℤ)^2+(e:ℤ)^4 = 3*k) : False := by
  have h := prime_three_sq nd
  have he : ((e:ℤ)^4) % 3 = 0 ∨ ((e:ℤ)^4) % 3 = 1 := by
    have e4 : (e:ℤ)^4 = ((e:ℤ)^2)^2 := by ring
    rw [e4, sq ((e:ℤ)^2), Int.mul_emod]
    have hh : (e:ℤ)^2 % 3 = 0 ∨ (e:ℤ)^2 % 3 = 1 ∨ (e:ℤ)^2 % 3 = 2 := by omega
    rcases hh with h|h|h <;> rw [h] <;> decide
  omega

end CatalanCubes
