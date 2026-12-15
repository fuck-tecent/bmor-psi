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

private theorem bealStepLogbox_aux (H x a : ℕ) (hx : 1 < x) (ha : 3 ≤ a) (hxa : x ^ a ≤ H) :
    a ≤ Nat.log 2 H ∧ x ^ 3 ≤ H := by
  have h2a : 2 ^ a ≤ H := Nat.le_trans (Nat.pow_le_pow_left hx a) hxa
  have hH_pos : H ≠ 0 := by
    have : 0 < 2 ^ a := Nat.pow_pos (by decide)
    omega
  exact ⟨(Nat.le_log_iff_pow_le (by decide) hH_pos).mpr h2a,
    Nat.le_trans (Nat.pow_le_pow_right (by omega) ha) hxa⟩

theorem Conjectures.Erdos.BealStepMarkbox : ((let mark := fun n : ℕ => n = 4 ∨ (Nat.Prime n ∧ 3 ≤ n); ∀ H : ℕ, (∀ x y z a b c : ℕ, 1 < x → 1 < y → 1 < z → mark a → mark b → mark c → x^a + y^b = z^c → Nat.gcd (Nat.gcd x y) z = 1 → z^c ≤ H → a ≤ Nat.log 2 H → b ≤ Nat.log 2 H → c ≤ Nat.log 2 H → x^3 ≤ H → y^3 ≤ H → z^3 ≤ H → False) → ∀ x y z a b c : ℕ, 1 < x → 1 < y → 1 < z → 3 ≤ a → 3 ≤ b → 3 ≤ c → x^a + y^b = z^c → Nat.gcd (Nat.gcd x y) z = 1 → z^c ≤ H → False)) := by
  intro mark H hred x y z a b c hx hy hz ha hb hc heq hgcd hH
  rcases bealStepMarkbase_aux x a hx ha with ⟨u, i, hu, hmi, _, hui, hpfu⟩
  rcases bealStepMarkbase_aux y b hy hb with ⟨v, j, hv, hmj, _, hvj, hpfv⟩
  rcases bealStepMarkbase_aux z c hz hc with ⟨w, k, hw, hmk, _, hwk, hpfw⟩
  have hgcd' : Nat.gcd (Nat.gcd u v) w = 1 := by
    by_contra hne
    set g := Nat.gcd (Nat.gcd u v) w
    have hp := Nat.minFac_prime hne
    have hpg : g.minFac ∣ g := Nat.minFac_dvd g
    have hpu : g.minFac ∣ u := dvd_trans hpg (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
    have hpv : g.minFac ∣ v := dvd_trans hpg (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
    have hpw : g.minFac ∣ w := dvd_trans hpg (Nat.gcd_dvd_right _ _)
    have hpx : g.minFac ∣ x := (Nat.mem_primeFactors.mp (hpfu ▸ Nat.mem_primeFactors.mpr ⟨hp, hpu, by omega⟩)).2.1
    have hpy : g.minFac ∣ y := (Nat.mem_primeFactors.mp (hpfv ▸ Nat.mem_primeFactors.mpr ⟨hp, hpv, by omega⟩)).2.1
    have hpz : g.minFac ∣ z := (Nat.mem_primeFactors.mp (hpfw ▸ Nat.mem_primeFactors.mpr ⟨hp, hpw, by omega⟩)).2.1
    exact hp.not_dvd_one (hgcd ▸ Nat.dvd_gcd (Nat.dvd_gcd hpx hpy) hpz)
  have heq' : u ^ i + v ^ j = w ^ k := by rw [hui, hvj, hwk]; exact heq
  have hwkH : w ^ k ≤ H := by rw [hwk]; exact hH
  have huiH : u ^ i ≤ H := by omega
  have hvjH : v ^ j ≤ H := by omega
  have hi3 : 3 ≤ i := by rcases hmi with rfl | ⟨_, h⟩ <;> omega
  have hj3 : 3 ≤ j := by rcases hmj with rfl | ⟨_, h⟩ <;> omega
  have hk3 : 3 ≤ k := by rcases hmk with rfl | ⟨_, h⟩ <;> omega
  have hbu := bealStepLogbox_aux H u i hu hi3 huiH
  have hbv := bealStepLogbox_aux H v j hv hj3 hvjH
  have hbw := bealStepLogbox_aux H w k hw hk3 hwkH
  exact hred u v w i j k hu hv hw hmi hmj hmk heq' hgcd' hwkH hbu.1 hbv.1 hbw.1 hbu.2 hbv.2 hbw.2
