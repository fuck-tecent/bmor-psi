import Mathlib

theorem Conjectures.PrimeCertificates.PocklingtonPartialFactorUniversalWitness : (by
  classical
  exact
    ∀ n F : ℕ, Odd n → 2 < n → F ∣ (n-1) → n < F^2 →
      (Nat.Prime n ↔ ∀ q ∈ F.primeFactors, ∃ a ∈ Finset.Ico 1 n,
        a^(n-1) % n = 1 ∧ Nat.gcd (a^((n-1)/q)-1) n = 1)) := by
  intro n F _ hn hF hs
  have hn' : 1 < n := by omega
  have hn₀ : n - 1 ≠ 0 := by omega
  have hF₀ : F ≠ 0 := ne_zero_of_dvd_ne_zero hn₀ hF
  have hc (a b k : ℕ) (ha : 0 < a) :
      k ∣ (a ^ b - 1) ↔ (a : ZMod k) ^ b = 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ ha),
      Nat.cast_pow, Nat.cast_one, sub_eq_zero]
  constructor
  · intro h q hq
    have : Fact n.Prime := ⟨h⟩
    have : Fact (1 < n) := ⟨hn'⟩
    obtain ⟨a, ha, hd⟩ := reverse_lucas_primality n h
    have hap : 0 < a.val := by
      apply Nat.pos_of_ne_zero
      intro hz
      have he : a = 0 := by simpa using congrArg (fun t : ℕ => (t : ZMod n)) hz
      simp [he, zero_pow hn₀] at ha
    refine ⟨a.val,Finset.mem_Ico.mpr ⟨hap, a.val_lt⟩,?_,?_⟩
    · rw [← ZMod.val_natCast, Nat.cast_pow, ZMod.natCast_zmod_val,ha,ZMod.val_one]
    · obtain ⟨hpq,hqF,_⟩ := Nat.mem_primeFactors.mp hq
      apply Nat.coprime_iff_gcd_eq_one.mp
      apply Nat.Coprime.symm
      rw [h.coprime_iff_not_dvd, hc _ _ _ hap, ZMod.natCast_zmod_val]
      exact hd q hpq (hqF.trans hF)
  · intro hw
    by_contra hnprime
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime hn'.ne'
    have : Fact p.Prime := ⟨hp⟩
    have hpdiv : p ∣ n := Nat.minFac_dvd _
    let d := (n-1).gcd (p-1)
    have hd : d ∣ n-1 := Nat.gcd_dvd_left _ _
    have hcop : F.Coprime ((n-1)/d) := by
      apply Nat.coprime_of_dvd
      intro q hq hqF hqd
      obtain ⟨a,hai,hmod,hprim⟩ := hw q (Nat.mem_primeFactors.mpr ⟨hq,hqF,hF₀⟩)
      have he : (a:ZMod p)^(n-1) = 1 := by
        have hu : a^(n-1) ≡ 1 [MOD n] := hmod.trans (Nat.mod_eq_of_lt hn').symm
        simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hu.of_dvd hpdiv)
      have ha : (a:ZMod p) ≠ 0 := by
        intro hz
        simp [hz,zero_pow hn₀] at he
      have ho : orderOf (a:ZMod p) ∣ d :=
        Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one he)
          (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha))
      have hdq : d ∣ (n-1)/q := by
        rw [Nat.dvd_div_iff_mul_dvd (hqF.trans hF),mul_comm]
        exact (Nat.dvd_div_iff_mul_dvd hd).mp hqd
      apply hp.not_dvd_one
      rw [← hprim]
      exact Nat.dvd_gcd ((hc _ _ p (Finset.mem_Ico.mp hai).1).mpr
        (orderOf_dvd_iff_pow_eq_one.mp (ho.trans hdq))) hpdiv
    have hFd : F ∣ d := hcop.dvd_of_dvd_mul_right (by rwa [Nat.mul_div_cancel' hd])
    have hle : F ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt)
      (hFd.trans (Nat.gcd_dvd_right _ _))
    have hle' : F ≤ p := by omega
    exact hs.not_ge ((Nat.pow_le_pow_left hle' 2).trans
      (Nat.minFac_sq_le_self (by omega) hnprime))
