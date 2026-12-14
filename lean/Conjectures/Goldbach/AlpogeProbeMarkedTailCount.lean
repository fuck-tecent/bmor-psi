import Mathlib

theorem Conjectures.Goldbach.AlpogeProbeMarkedTailCount : (by
  classical
  exact
    ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → let n := a*b*(a+b)
    ∀ p : ℕ, p.Prime →
      ((Finset.Icc 2 n).filter fun k => p^k ∣ n).card + (if p ∣ n then 1 else 0) =
        a.factorization p + b.factorization p + (a+b).factorization p) := by
  classical
  intro a b ha hb _hab n p hp
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have hab0 : a * b ≠ 0 := mul_ne_zero ha0 hb0
  have hsum0 : a + b ≠ 0 := by omega
  have hn0 : n ≠ 0 := mul_ne_zero hab0 hsum0
  have hfac_n : n.factorization p =
      a.factorization p + b.factorization p + (a + b).factorization p := by
    dsimp only [n]
    rw [Nat.factorization_mul hab0 hsum0, Nat.factorization_mul ha0 hb0,
      Finsupp.coe_add, Finsupp.coe_add, Pi.add_apply, Pi.add_apply]
  rw [← hfac_n]
  set e : ℕ := n.factorization p
  have he_le : e ≤ n := by
    have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
    have hpe_le : p ^ e ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpe_dvd
    have h2e : e < 2 ^ e := Nat.lt_two_pow_self
    have hpow : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le e
    omega
  have hset : (Finset.Icc 2 n).filter (fun k : ℕ => p ^ k ∣ n) = Finset.Icc 2 e := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, hp.pow_dvd_iff_le_factorization hn0]
    constructor
    · rintro ⟨⟨hk2, _⟩, hke⟩
      exact ⟨hk2, hke⟩
    · rintro ⟨hk2, hke⟩
      exact ⟨⟨hk2, hke.trans he_le⟩, hke⟩
  rw [hset, Nat.card_Icc]
  have hdvd_iff : p ∣ n ↔ 1 ≤ e := by
    simpa only [pow_one] using hp.pow_dvd_iff_le_factorization (k := 1) hn0
  by_cases hdvd : p ∣ n
  · have h1 : 1 ≤ e := hdvd_iff.mp hdvd
    simp only [hdvd, ↓reduceIte]
    omega
  · have h0 : e = 0 := by
      have hnot : ¬ (1 ≤ e) := mt hdvd_iff.mpr hdvd
      omega
    simp only [hdvd, ↓reduceIte]
    omega
