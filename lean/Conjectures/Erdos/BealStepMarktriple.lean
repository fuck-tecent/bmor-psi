import Mathlib

private theorem bealStepMarkbase_aux (x a : ℕ) (hx : 1 < x) (ha : 3 ≤ a) :
    ∃ u d : ℕ, 1 < u ∧ (d = 4 ∨ (Nat.Prime d ∧ 3 ≤ d)) ∧ d ∣ a ∧
      u ^ d = x ^ a ∧ u.primeFactors = x.primeFactors := by
  have hex : ∃ d : ℕ, (d = 4 ∨ (Nat.Prime d ∧ 3 ≤ d)) ∧ d ∣ a := by
    by_cases hodd : ∃ p : ℕ, Nat.Prime p ∧ 3 ≤ p ∧ p ∣ a
    · rcases hodd with ⟨p, hp, hp3, hpa⟩
      exact ⟨p, Or.inr ⟨hp, hp3⟩, hpa⟩
    · refine ⟨4, Or.inl rfl, ?_⟩
      by_contra h4
      have h2dvd : 2 ∣ a := by
        have hp := Nat.minFac_prime (by omega : a ≠ 1)
        have hdvd := Nat.minFac_dvd a
        by_contra h2
        have hge3 : 3 ≤ a.minFac := by
          have := hp.two_le
          have hne2 : a.minFac ≠ 2 := fun he => h2 (he ▸ hdvd)
          omega
        exact hodd ⟨a.minFac, hp, hge3, hdvd⟩
      rcases h2dvd with ⟨m, rfl⟩
      have hmp := Nat.minFac_prime (by omega : m ≠ 1)
      have hmdvd := Nat.minFac_dvd m
      have hne2 : m.minFac ≠ 2 := by
        intro he
        rcases (he ▸ hmdvd : 2 ∣ m) with ⟨t, rfl⟩
        exact h4 ⟨t, by ring⟩
      have hge3 : 3 ≤ m.minFac := by
        have := hmp.two_le
        omega
      exact hodd ⟨m.minFac, hmp, hge3, dvd_mul_of_dvd_right hmdvd 2⟩
  rcases hex with ⟨d, hmd, ⟨q, hq⟩⟩
  have hq_pos : 0 < q := by
    by_contra hq0
    have : q = 0 := by omega
    rw [this, mul_zero] at hq
    omega
  refine ⟨x ^ q, d, one_lt_pow₀ hx (Nat.ne_of_gt hq_pos), hmd, ⟨q, hq⟩, ?_,
    Nat.primeFactors_pow x (Nat.ne_of_gt hq_pos)⟩
  rw [← Nat.pow_mul, Nat.mul_comm, ← hq]

theorem Conjectures.Erdos.BealStepMarktriple : ((let mark := fun n : ℕ => n = 4 ∨ (Nat.Prime n ∧ 3 ≤ n); ∀ x y z a b c : ℕ, 1 < x → 1 < y → 1 < z → 3 ≤ a → 3 ≤ b → 3 ≤ c → x^a + y^b = z^c → Nat.gcd (Nat.gcd x y) z = 1 → ∃ u v w i j k : ℕ, 1 < u ∧ 1 < v ∧ 1 < w ∧ mark i ∧ mark j ∧ mark k ∧ i ∣ a ∧ j ∣ b ∧ k ∣ c ∧ u^i = x^a ∧ v^j = y^b ∧ w^k = z^c ∧ Nat.gcd (Nat.gcd u v) w = 1 ∧ (u*v*w).primeFactors = (x*y*z).primeFactors)) := by
  intro mark x y z a b c hx hy hz ha hb hc _ hgcd
  rcases bealStepMarkbase_aux x a hx ha with ⟨u, i, hu, hmi, hia, hui, hpfu⟩
  rcases bealStepMarkbase_aux y b hy hb with ⟨v, j, hv, hmj, hjb, hvj, hpfv⟩
  rcases bealStepMarkbase_aux z c hz hc with ⟨w, k, hw, hmk, hkc, hwk, hpfw⟩
  refine ⟨u, v, w, i, j, k, hu, hv, hw, hmi, hmj, hmk, hia, hjb, hkc, hui, hvj, hwk, ?_, ?_⟩
  · by_contra hne
    set g := Nat.gcd (Nat.gcd u v) w
    have hg_ne1 : g ≠ 1 := hne
    have hp := Nat.minFac_prime hg_ne1
    have hpg : g.minFac ∣ g := Nat.minFac_dvd g
    have hpu : g.minFac ∣ u := dvd_trans hpg (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
    have hpv : g.minFac ∣ v := dvd_trans hpg (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
    have hpw : g.minFac ∣ w := dvd_trans hpg (Nat.gcd_dvd_right _ _)
    have hpx : g.minFac ∣ x := (Nat.mem_primeFactors.mp (hpfu ▸ Nat.mem_primeFactors.mpr ⟨hp, hpu, by omega⟩)).2.1
    have hpy : g.minFac ∣ y := (Nat.mem_primeFactors.mp (hpfv ▸ Nat.mem_primeFactors.mpr ⟨hp, hpv, by omega⟩)).2.1
    have hpz : g.minFac ∣ z := (Nat.mem_primeFactors.mp (hpfw ▸ Nat.mem_primeFactors.mpr ⟨hp, hpw, by omega⟩)).2.1
    have hp1 : g.minFac ∣ 1 := hgcd ▸ Nat.dvd_gcd (Nat.dvd_gcd hpx hpy) hpz
    exact hp.not_dvd_one hp1
  · rw [Nat.primeFactors_mul (by positivity) (by omega),
        Nat.primeFactors_mul (by omega) (by omega),
        Nat.primeFactors_mul (by positivity) (by omega),
        Nat.primeFactors_mul (by omega) (by omega),
        hpfu, hpfv, hpfw]
