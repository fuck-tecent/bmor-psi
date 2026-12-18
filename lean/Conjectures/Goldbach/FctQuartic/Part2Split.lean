import Mathlib
-- Adapted from the earlier fct_quartic team workspace, retaining the small exponent proofs.

namespace FctQuarticProof

private theorem split_coprime_power {r s z n : ℕ} (hn : 0 < n) (hc : Nat.Coprime r s)
    (he : r * s = z^n) :
    ∃ a b : ℕ, Nat.Coprime a b ∧ r = a^n ∧ s = b^n ∧ z = a*b := by
  have hunit {x y : ℕ} (h : Nat.Coprime x y) : IsUnit (gcd x y) := by
    change IsUnit (Nat.gcd x y)
    rw [h.gcd_eq_one]
    exact isUnit_one
  obtain ⟨a, ha⟩ := exists_eq_pow_of_mul_eq_pow (hunit hc) he
  obtain ⟨b, hb⟩ := exists_eq_pow_of_mul_eq_pow (hunit hc.symm) ((Nat.mul_comm s r).trans he)
  refine ⟨a, b, ?_, ha, hb, ?_⟩
  · rwa [ha, hb, Nat.coprime_pow_left_iff hn, Nat.coprime_pow_right_iff hn] at hc
  · apply (Nat.pow_left_inj hn.ne').mp
    rw [mul_pow, ← ha, ← hb, he]

-- Assign both factors of two to the side opposite the odd half.
private theorem split_halves {r s z n : ℕ} (hn : 0 < n) (hc : Nat.Coprime r s)
    (hr : Odd r) (he : (2*r) * (2*s) = z^n) :
    ∃ a b : ℕ, Nat.Coprime a b ∧ Odd a ∧ z = 2*a*b ∧
      2*r = 2*a^n ∧ 2*s = 2^(n-1)*b^n := by
  have hcp := hr.coprime_two_right.mul_right (hr.coprime_two_right.mul_right hc)
  have hprod : r * (2 * (2 * s)) = z^n := by
    rw [← he]
    ring
  obtain ⟨a, d, had, ha, hd, hz⟩ := split_coprime_power hn hcp hprod
  have hd2 : 2 ∣ d := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ d ^ n by rw [← hd]; exact dvd_mul_right _ _)
  obtain ⟨b, rfl⟩ := hd2
  refine ⟨a, b, had.of_dvd_right (dvd_mul_left _ _), ?_, ?_, by rw [ha], ?_⟩
  · rwa [← Nat.odd_pow_iff hn.ne', ← ha]
  · rw [hz]
    ring
  · apply Nat.mul_left_cancel (show 0 < 2 by decide)
    rw [hd, mul_pow, ← Nat.mul_assoc 2 (2^(n-1)) (b^n), ← pow_succ', Nat.sub_add_cancel hn]

theorem split_diff {u v z n : ℕ} (hu : 0 < u) (hv : 0 < v) (hz : 1 < z) (hn : 5 ≤ n)
    (hc : Nat.Coprime u v) (he : v^2 + z^n = u^2) :
    (∃ a b : ℕ, Nat.Coprime a b ∧ Odd a ∧ Odd b ∧ u+v = a^n ∧ u-v = b^n ∧ z = a*b) ∨
    (∃ a b : ℕ, Nat.Coprime a b ∧ Odd a ∧ z = 2*a*b ∧
      ((u+v = 2*a^n ∧ u-v = 2^(n-1)*b^n) ∨ (u-v = 2*a^n ∧ u+v = 2^(n-1)*b^n))) := by
  have hn' : 0 < n := by omega
  have hmul : (u+v)*u = z^n + (u+v)*v := by nlinarith
  have hvu : v < u := by
    apply (Nat.mul_lt_mul_left (add_pos hu hv)).mp
    rw [hmul]
    exact Nat.lt_add_of_pos_left (by positivity)
  have hprod : (u+v)*(u-v) = z^n := by
    rw [Nat.mul_sub, hmul, Nat.add_sub_cancel]
  have hd₁ := Nat.gcd_dvd_left (u+v) (u-v)
  have hd₂ := Nat.gcd_dvd_right (u+v) (u-v)
  have hd : Nat.gcd (u+v) (u-v) ∣ 2 := by
    have hd' := Nat.dvd_gcd (Nat.dvd_add hd₁ hd₂) (Nat.dvd_sub hd₁ hd₂)
    rwa [show u+v+(u-v) = 2*u by omega, show u+v-(u-v) = 2*v by omega,
      Nat.gcd_mul_left, hc.gcd_eq_one, Nat.mul_one] at hd'
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with hg | hg
  · left
    have oddSum : Odd (u+v) := by
      rw [Nat.odd_iff]
      by_contra h
      have h2 := Nat.dvd_gcd (show 2 ∣ u+v by omega) (show 2 ∣ u-v by omega)
      rw [hg] at h2
      omega
    have oddDiff : Odd (u-v) := by
      rw [Nat.odd_iff] at oddSum ⊢
      omega
    obtain ⟨a, b, hab, ha, hb, h⟩ := split_coprime_power hn' hg hprod
    exact ⟨a, b, hab, (Nat.odd_pow_iff hn'.ne').mp (ha ▸ oddSum),
      (Nat.odd_pow_iff hn'.ne').mp (hb ▸ oddDiff), ha, hb, h⟩
  · right
    rw [hg] at hd₁ hd₂
    obtain ⟨r, hr⟩ := hd₁
    obtain ⟨s, hs⟩ := hd₂
    rw [hr, hs] at hg hprod ⊢
    rw [Nat.gcd_mul_left] at hg
    have hcop : Nat.Coprime r s := by
      change Nat.gcd r s = 1
      omega
    by_cases ho : Odd r
    · obtain ⟨a, b, hab, ha, h, hf⟩ := split_halves hn' hcop ho hprod
      exact ⟨a, b, hab, ha, h, .inl hf⟩
    · have hs' : Odd s := by
        rw [Nat.odd_iff] at ho
        exact (hcop.symm.of_dvd_right (show 2 ∣ r by omega)).odd_of_right
      rw [Nat.mul_comm (2*r)] at hprod
      obtain ⟨a, b, hab, ha, h, hf⟩ := split_halves hn' hcop.symm hs' hprod
      exact ⟨a, b, hab, ha, h, .inr hf⟩

end FctQuarticProof
