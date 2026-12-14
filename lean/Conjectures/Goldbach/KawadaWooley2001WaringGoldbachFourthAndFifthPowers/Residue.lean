import Mathlib

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem KawadaWooley.kawada_residue (p : Fin 14 → ℕ)
    (hp : ∀ i : Fin 14, 7 ≤ p i ∧ (p i).Prime) :
    (∑ i : Fin 14, (p i) ^ 4) % 240 = 14 := by
  have units : ∀ a : Fin 240, (a.val).Coprime 240 → a.val ^ 4 % 240 = 1 := by decide
  have term (i : Fin 14) : (p i) ^ 4 ≡ 1 [MOD 240] := by
    obtain ⟨h7, hprime⟩ := hp i
    have hcop : (p i).Coprime 240 := by
      rw [hprime.coprime_iff_not_dvd]
      intro h
      rw [show 240 = 2 ^ 4 * 3 * 5 by decide, hprime.dvd_mul, hprime.dvd_mul] at h
      rcases h with (h | h) | h
      · have h2 := Nat.le_of_dvd (by decide : 0 < 2) (hprime.dvd_of_dvd_pow h)
        omega
      · have h3 := Nat.le_of_dvd (by decide : 0 < 3) h
        omega
      · have h5 := Nat.le_of_dvd (by decide : 0 < 5) h
        omega
    change (p i) ^ 4 % 240 = 1
    rw [Nat.pow_mod]
    apply units ⟨p i % 240, Nat.mod_lt _ (by decide)⟩
    change Nat.gcd (p i % 240) 240 = 1
    rw [← Nat.gcd_rec]
    exact hcop.symm
  have hsum : (∑ i : Fin 14, (p i) ^ 4) ≡ (∑ _i : Fin 14, 1) [MOD 240] :=
    Nat.ModEq.sum fun i _ => term i
  simpa [Nat.ModEq] using hsum
