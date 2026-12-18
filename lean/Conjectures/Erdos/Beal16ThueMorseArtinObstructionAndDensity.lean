import Mathlib

theorem EA_sq5 : ∀ c : ZMod 5, ((2:ℕ) : ZMod 5) ≠ c * c ∧ ((3:ℕ) : ZMod 5) ≠ c * c := by
  decide

theorem EA_elem (p : ℕ) (hp : Nat.Prime p) (h7 : 7 ≤ p) (h3 : p % 3 = 2)
    (h5 : p % 5 = 2 ∨ p % 5 = 3) :
    p % 24 ≠ 1 ∧ p % 24 ≠ 19 ∧
      (orderOf (5 : ZMod p) ≠ p - 1 →
        ∃ r : ℕ, Nat.Prime r ∧ 7 ≤ r ∧ r ∣ (p - 1) ∧
          (5 : ZMod p) ^ ((p - 1) / r) = 1) := by
  refine ⟨by omega, by omega, ?_⟩
  intro hne
  have := Fact.mk hp
  have h50 : (5 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((5 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h'
    omega
  have hpow : (5 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h50
  have hdvd : orderOf (5 : ZMod p) ∣ p - 1 := orderOf_dvd_of_pow_eq_one hpow
  obtain ⟨k, hk⟩ := hdvd
  have hk1 : k ≠ 1 := by
    rintro rfl
    rw [mul_one] at hk
    exact hne hk.symm
  obtain ⟨r, hr, hrk⟩ := Nat.exists_prime_and_dvd hk1
  obtain ⟨m, hm⟩ := hrk
  have hrdvd : r ∣ p - 1 := ⟨orderOf (5 : ZMod p) * m, by rw [hk, hm]; ring⟩
  have hdiv : (p - 1) / r = orderOf (5 : ZMod p) * m := by
    rw [hk, hm, show orderOf (5 : ZMod p) * (r * m) = r * (orderOf (5 : ZMod p) * m) by ring]
    exact Nat.mul_div_cancel_left _ hr.pos
  have hpowr : (5 : ZMod p) ^ ((p - 1) / r) = 1 := by
    rw [hdiv, pow_mul, pow_orderOf_eq_one, one_pow]
  refine ⟨r, hr, ?_, hrdvd, hpowr⟩
  by_contra hlt
  push_neg at hlt
  interval_cases r
  · exact absurd hr (by norm_num)
  · exact absurd hr (by norm_num)
  · -- r = 2
    have hp2 : p / 2 = (p - 1) / 2 := by omega
    have hsq : IsSquare (5 : ZMod p) := (ZMod.euler_criterion p h50).2 (by rw [hp2]; exact hpowr)
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    have hrec := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := p)
      (by norm_num) (by omega)
    have hsq' : IsSquare ((5 : ℕ) : ZMod p) := by exact_mod_cast hsq
    have h5sq : IsSquare ((p : ℕ) : ZMod 5) := hrec.2 hsq'
    rw [← ZMod.natCast_mod p 5] at h5sq
    obtain ⟨c, hc⟩ := h5sq
    have hall := EA_sq5 c
    rcases h5 with h | h <;> rw [h] at hc
    · exact hall.1 hc
    · exact hall.2 hc
  · -- r = 3
    omega
  · exact absurd hr (by norm_num)
  · omega
  · exact absurd hr (by norm_num)

theorem Conjectures.Erdos.Beal16ThueMorseArtinObstructionAndDensity : (∀ (prescreenCount primeCount : ℕ → ℕ),
  let TMArtinDensity : Prop :=
    ∀ ε : ℚ, 0 < ε →
      ∃ R : ℕ, 7 ≤ R ∧
        ∃ X0 : ℕ, ∀ X : ℕ, X0 ≤ X → 0 < primeCount X →
          (1 : ℚ) / 8 - ((1 : ℚ) / 4) *
            ((Finset.Icc 7 R).sum (fun n => (1 : ℚ) / ((n : ℚ) * ((n : ℚ) - 1)))) - ε
            ≤ (prescreenCount X : ℚ) / (primeCount X : ℚ)
  ((∀ p : ℕ, Nat.Prime p → 7 ≤ p → p % 3 = 2 → (p % 5 = 2 ∨ p % 5 = 3) →
      p % 24 ≠ 1 ∧ p % 24 ≠ 19 ∧
      (orderOf (5 : ZMod p) ≠ p - 1 →
        ∃ r : ℕ, Nat.Prime r ∧ 7 ≤ r ∧ r ∣ (p - 1) ∧
          (5 : ZMod p) ^ ((p - 1) / r) = 1)) → TMArtinDensity) →
  (∀ p : ℕ, Nat.Prime p → 7 ≤ p → p % 3 = 2 → (p % 5 = 2 ∨ p % 5 = 3) →
    p % 24 ≠ 1 ∧ p % 24 ≠ 19 ∧
    (orderOf (5 : ZMod p) ≠ p - 1 →
      ∃ r : ℕ, Nat.Prime r ∧ 7 ≤ r ∧ r ∣ (p - 1) ∧
        (5 : ZMod p) ^ ((p - 1) / r) = 1)) ∧
  TMArtinDensity) := by
  intro prescreenCount primeCount TMArtinDensity hyp
  exact ⟨EA_elem, hyp EA_elem⟩
