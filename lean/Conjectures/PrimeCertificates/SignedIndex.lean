import Mathlib

theorem Conjectures.PrimeCertificates.SignedIndex : (by
  classical
  exact
    ∀ (r n a M h : ℕ), Nat.Prime r → Nat.Coprime n r → Odd M →
      r - 1 = 2 * 2 ^ a * M * h →
      (∀ l : ℕ, Nat.Prime l → l ∣ M → (n : ZMod r) ^ ((r - 1) / l) ≠ 1) →
      ∃ d : ℕ, d ∣ 2 ^ a ∧ ∀ j : ℕ,
        (((n : ZMod r) ^ h) ^ j = 1 ∨ ((n : ZMod r) ^ h) ^ j = -1) ↔ M * d ∣ j) := by
  intro r n a M h hr hn hOdd hfac htest
  letI : Fact (Nat.Prime r) := ⟨hr⟩
  have hn0 : (n : ZMod r) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hr.coprime_iff_not_dvd.mp hn.symm
  let x := (n : ZMod r) ^ h
  let k := orderOf (x ^ 2)
  have hpow (j : ℕ) : k ∣ j ↔ (n : ZMod r) ^ (h * 2 * j) = 1 := by
    rw [pow_mul, pow_mul, ← orderOf_dvd_iff_pow_eq_one]
  have hk : k ∣ 2 ^ a * M := by
    apply (hpow _).mpr
    rw [show h * 2 * (2 ^ a * M) = r - 1 by rw [hfac]; ring]
    exact ZMod.pow_card_sub_one_eq_one hn0
  obtain ⟨u, hu⟩ := hk
  have hcop : Nat.Coprime M u := by
    apply Nat.coprime_of_dvd
    intro l hl hlM hlu
    obtain ⟨v, hv⟩ := hlu
    apply htest l hl hlM
    have he : r - 1 = l * (h * 2 * (k * v)) := by
      calc
        r - 1 = h * 2 * (2 ^ a * M) := by rw [hfac]; ring
        _ = l * (h * 2 * (k * v)) := by rw [hu, hv]; ring
    rw [he, Nat.mul_div_cancel_left _ hl.pos]
    exact (hpow _).mp (dvd_mul_right k v)
  have hMk : M ∣ k := by
    apply hcop.dvd_of_dvd_mul_left
    rw [Nat.mul_comm u k, ← hu]
    exact dvd_mul_left M _
  obtain ⟨d, hd⟩ := hMk
  refine ⟨d, ?_, ?_⟩
  · have hM : 0 < M := by obtain ⟨w, hw⟩ := hOdd; omega
    apply Nat.dvd_of_mul_dvd_mul_left hM
    rw [← hd, Nat.mul_comm M, hu]
    exact dvd_mul_right _ _
  · intro j
    change x ^ j = 1 ∨ x ^ j = -1 ↔ M * d ∣ j
    rw [← sq_eq_one_iff, ← pow_mul, Nat.mul_comm j, pow_mul, ← hd]
    exact orderOf_dvd_iff_pow_eq_one.symm
