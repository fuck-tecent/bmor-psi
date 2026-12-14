import Mathlib

theorem Conjectures.GoldbachOther.FactorCertificate : (by
  classical
  exact ∀ n : ℕ, Odd n → (¬ (∃ p a : ℕ, Nat.Prime p ∧ 0 < a ∧ n = p + 2 * a ^ 2) ↔
    (∀ a : ℕ, 1 ≤ a → 2 * a ^ 2 + 3 ≤ n →
      ∃ d e : ℕ, 1 < d ∧ 1 < e ∧ n = d * e + 2 * a ^ 2))) := by
  intro n hn
  constructor
  · intro absent a ha hsize
    let w := n - 2*a^2
    have lower : 3 ≤ w := by unfold w; omega
    have value : n = w + 2*a^2 := by unfold w; omega
    have np : ¬ Nat.Prime w := fun hp => absent ⟨w,a,hp,ha,value⟩
    obtain ⟨d,e,dl,el,eq⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ w)).mp np
    have d1 : 1 < d := by
      by_contra! small
      have bad := Nat.mul_le_mul_right e small
      rw [eq,one_mul] at bad
      omega
    have e1 : 1 < e := by
      by_contra! small
      have bad := Nat.mul_le_mul_left d small
      rw [eq,mul_one] at bad
      omega
    exact ⟨d,e,d1,e1,by rw [eq];exact value⟩
  · rintro cert ⟨p,a,hp,ha,eq⟩
    obtain ⟨k,hk⟩ := hn
    have lower := hp.two_le
    obtain ⟨d,e,hd,he,val⟩ := cert a ha (by omega)
    have prod : p = d*e := by omega
    have eqd := (hp.eq_one_or_self_of_dvd d ⟨e,prod⟩).resolve_left (by omega)
    have lt : d < d*e := by
      simpa using Nat.mul_lt_mul_of_pos_left he (by omega : 0 < d)
    omega
