import Mathlib

private lemma my_geom_sum_mul_pred (r : ℕ) (hr : 1 ≤ r) :
    ∀ k : ℕ, (r - 1) * (∑ i ∈ Finset.range k, r ^ i) + 1 = r ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, mul_add]
    have ih := my_geom_sum_mul_pred r hr k
    have h1 : (r - 1) * r ^ k + r ^ k = r ^ (k + 1) := by
      have hr' : (r - 1) + 1 = r := by omega
      calc
        (r - 1) * r ^ k + r ^ k = ((r - 1) + 1) * r ^ k := by ring
        _ = r * r ^ k := by rw [hr']
        _ = r ^ (k + 1) := by rw [pow_succ']
    omega

private lemma my_divisors_sum_prime_pow {r : ℕ} (hr : r.Prime) (e : ℕ) :
    (r ^ e).divisors.sum id = ∑ i ∈ Finset.range (e + 1), r ^ i := by
  rw [Nat.divisors_prime_pow hr]
  simp

private lemma my_geom_sum_lt_two_mul_pow {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) :
    ∑ i ∈ Finset.range k, r ^ i < 2 * r ^ (k - 1) := by
  have hgeom := my_geom_sum_mul_pred r (by omega) k
  have hrk : r ^ k = r * r ^ (k - 1) := by
    have hk' : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk', pow_succ']
  have hmul : r * r ^ (k - 1) ≤ (r - 1) * (2 * r ^ (k - 1)) := by
    have h2 : r ≤ (r - 1) * 2 := by omega
    calc
      r * r ^ (k - 1) ≤ ((r - 1) * 2) * r ^ (k - 1) := Nat.mul_le_mul_right _ h2
      _ = (r - 1) * (2 * r ^ (k - 1)) := by ring
  have hlt : (r - 1) * (∑ i ∈ Finset.range k, r ^ i) < (r - 1) * (2 * r ^ (k - 1)) := by
    omega
  exact Nat.lt_of_mul_lt_mul_left hlt

theorem Conjectures.OddPerfect.RedBShortOrderSourceFourthPowerCap : (
by
  classical
  exact
    ∀ n a b c : ℕ, Odd n → n.Perfect →
      a ∈ n.primeFactors → b ∈ n.primeFactors → c ∈ n.primeFactors →
      a < b → b < c →
      (∀ p ∈ n.primeFactors, p ≠ b → p ≠ c → p ≤ a) →
      n.factorization a = 2 → n.factorization b = 2 → n.factorization c = 1 →
      let t := n / (a^2*b^2*c)
      let u := ∏ q ∈ t.primeFactors, q^(min 4 (t.factorization q))
      (∃ r ∈ t.primeFactors, c ∣ (r^(t.factorization r)).divisors.sum id ∧
        orderOf (r : ZMod c) ≤ 5) →
      c < 2*u ∧ c^5 < 2^7*a^2*b^2*u^7
) := by
  intro n a b c _ hn_perf ha hb hc hab hbc hmax hfa hfb hfc t u
  rintro ⟨r, hr_mem, hcr_dvd, hord⟩
  have hn_pos : 0 < n := hn_perf.2
  have ha_p : a.Prime := Nat.prime_of_mem_primeFactors ha
  have hb_p : b.Prime := Nat.prime_of_mem_primeFactors hb
  have hc_p : c.Prime := Nat.prime_of_mem_primeFactors hc
  have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have ha2_dvd : a ^ 2 ∣ n := by
    rw [← hfa]
    exact Nat.ordProj_dvd n a
  have hb2_dvd : b ^ 2 ∣ n := by
    rw [← hfb]
    exact Nat.ordProj_dvd n b
  have hc_dvd : c ∣ n := Nat.dvd_of_mem_primeFactors hc
  have hab_cop : (a ^ 2).Coprime (b ^ 2) :=
    ((Nat.coprime_primes ha_p hb_p).mpr (Nat.ne_of_lt hab)).pow 2 2
  have hab2_dvd : a ^ 2 * b ^ 2 ∣ n := hab_cop.mul_dvd_of_dvd_of_dvd ha2_dvd hb2_dvd
  have habc_cop : (a ^ 2 * b ^ 2).Coprime c := by
    have hac : a.Coprime c := (Nat.coprime_primes ha_p hc_p).mpr (Nat.ne_of_lt (lt_trans hab hbc))
    have hbc_cop : b.Coprime c := (Nat.coprime_primes hb_p hc_p).mpr (Nat.ne_of_lt hbc)
    exact (hac.pow_left 2).mul_left (hbc_cop.pow_left 2)
  have habc_dvd : a ^ 2 * b ^ 2 * c ∣ n := habc_cop.mul_dvd_of_dvd_of_dvd hab2_dvd hc_dvd
  have ht_mul : t * (a ^ 2 * b ^ 2 * c) = n := Nat.div_mul_cancel habc_dvd
  have ht_dvd : t ∣ n := ⟨a ^ 2 * b ^ 2 * c, ht_mul.symm⟩
  have hr_dvd_t : r ∣ t := Nat.dvd_of_mem_primeFactors hr_mem
  have hr_dvd_n : r ∣ n := dvd_trans hr_dvd_t ht_dvd
  have hr_in_n : r ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hr_p, hr_dvd_n, Nat.ne_of_gt hn_pos⟩
  have hr_ne_c : r ≠ c := by
    intro hrc
    subst hrc
    have hc2_dvd : r ^ 2 ∣ n := by
      obtain ⟨m, hm⟩ := hr_dvd_t
      refine ⟨m * (a ^ 2 * b ^ 2), ?_⟩
      rw [← ht_mul, hm]
      ring
    have h2le : 2 ≤ n.factorization r :=
      (hr_p.pow_dvd_iff_le_factorization (Nat.ne_of_gt hn_pos)).mp hc2_dvd
    omega
  have hr_ne_b : r ≠ b := by
    intro hrb
    subst hrb
    have hb3_dvd : r ^ 3 ∣ n := by
      obtain ⟨m, hm⟩ := hr_dvd_t
      refine ⟨m * (a ^ 2 * c), ?_⟩
      rw [← ht_mul, hm]
      ring
    have h3le : 3 ≤ n.factorization r :=
      (hr_p.pow_dvd_iff_le_factorization (Nat.ne_of_gt hn_pos)).mp hb3_dvd
    omega
  have hr_le_a : r ≤ a := hmax r hr_in_n hr_ne_b hr_ne_c
  have hr_lt_c : r < c := lt_of_le_of_lt hr_le_a (lt_trans hab hbc)
  have hr_ge_2 : 2 ≤ r := hr_p.two_le
  set e := t.factorization r
  set k := orderOf (r : ZMod c)
  have hcr_geom : c ∣ ∑ i ∈ Finset.range (e + 1), r ^ i := by
    rwa [my_divisors_sum_prime_pow hr_p e] at hcr_dvd
  have hpow_eq_one : (r : ZMod c) ^ (e + 1) = 1 := by
    have hgeom := my_geom_sum_mul_pred r (by omega) (e + 1)
    have hcz : (((r - 1) * ∑ i ∈ Finset.range (e + 1), r ^ i : ℕ) : ZMod c) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      exact dvd_mul_of_dvd_right hcr_geom (r - 1)
    have hcast : ((r ^ (e + 1) : ℕ) : ZMod c) =
        (((r - 1) * ∑ i ∈ Finset.range (e + 1), r ^ i : ℕ) : ZMod c) + 1 := by
      rw [← hgeom, Nat.cast_add, Nat.cast_one]
    rw [Nat.cast_pow] at hcast
    rw [hcast, hcz, zero_add]
  have hk_dvd : k ∣ e + 1 := orderOf_dvd_of_pow_eq_one hpow_eq_one
  have hk_pos : 0 < k := by
    refine Nat.pos_of_ne_zero ?_
    intro hk0
    rw [hk0, zero_dvd_iff] at hk_dvd
    omega
  have hc_ndvd_pred : ¬ c ∣ r - 1 := by
    intro hdv
    have hle : c ≤ r - 1 := Nat.le_of_dvd (by omega) hdv
    omega
  have hk_ge_2 : 2 ≤ k := by
    by_contra hklt
    have hk1 : k = 1 := by omega
    have hr1 : (r : ZMod c) = 1 := by
      have h := pow_orderOf_eq_one (r : ZMod c)
      change (r : ZMod c) ^ k = 1 at h
      rw [hk1, pow_one] at h
      exact h
    have hzero : ((r - 1 : ℕ) : ZMod c) = 0 := by
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one, hr1, sub_self]
    exact hc_ndvd_pred ((ZMod.natCast_eq_zero_iff (r - 1) c).mp hzero)
  have hc_dvd_geom_k : c ∣ ∑ i ∈ Finset.range k, r ^ i := by
    have hgeom := my_geom_sum_mul_pred r (by omega) k
    have hpowk : (r : ZMod c) ^ k = 1 := pow_orderOf_eq_one (r : ZMod c)
    have hmul_zero : (((r - 1) * ∑ i ∈ Finset.range k, r ^ i : ℕ) : ZMod c) = 0 := by
      have hcast : (((r - 1) * ∑ i ∈ Finset.range k, r ^ i : ℕ) : ZMod c) + 1 = 1 := by
        have h1 : (((r - 1) * ∑ i ∈ Finset.range k, r ^ i + 1 : ℕ) : ZMod c) = ((r ^ k : ℕ) : ZMod c) :=
          congrArg (fun x : ℕ => (x : ZMod c)) hgeom
        rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, hpowk] at h1
        exact h1
      exact add_eq_right.mp hcast
    have hc_mul : c ∣ (r - 1) * ∑ i ∈ Finset.range k, r ^ i :=
      (ZMod.natCast_eq_zero_iff _ c).mp hmul_zero
    exact (hc_p.dvd_mul.mp hc_mul).resolve_left hc_ndvd_pred
  have hsum_pos : 0 < ∑ i ∈ Finset.range k, r ^ i := by
    have h0 : 0 ∈ Finset.range k := Finset.mem_range.mpr hk_pos
    have hle : r ^ 0 ≤ ∑ i ∈ Finset.range k, r ^ i :=
      Finset.single_le_sum (f := fun i => r ^ i) (fun _ _ => Nat.zero_le _) h0
    simp only [pow_zero] at hle
    omega
  have hc_lt_2rk : c < 2 * r ^ (k - 1) :=
    lt_of_le_of_lt (Nat.le_of_dvd hsum_pos hc_dvd_geom_k)
      (my_geom_sum_lt_two_mul_pow hr_ge_2 (by omega))
  have hk_le_e1 : k ≤ e + 1 := Nat.le_of_dvd (Nat.succ_pos e) hk_dvd
  have hk1_le_min : k - 1 ≤ min 4 e := by omega
  have hrk_le_u : r ^ (k - 1) ≤ u := by
    have hpow_le : r ^ (k - 1) ≤ r ^ (min 4 e) := Nat.pow_le_pow_right hr_p.pos hk1_le_min
    have hdvd_u : r ^ (min 4 e) ∣ u :=
      Finset.dvd_prod_of_mem (fun q => q ^ min 4 (t.factorization q)) hr_mem
    have hu_pos : 0 < u := by
      refine Finset.prod_pos ?_
      intro q hq
      exact pow_pos (Nat.prime_of_mem_primeFactors hq).pos _
    exact le_trans hpow_le (Nat.le_of_dvd hu_pos hdvd_u)
  have hc_lt_2u : c < 2 * u := lt_of_lt_of_le hc_lt_2rk (Nat.mul_le_mul_left 2 hrk_le_u)
  refine ⟨hc_lt_2u, ?_⟩
  have hc5 : c ^ 5 < (2 * u) ^ 5 := Nat.pow_lt_pow_left hc_lt_2u (by norm_num)
  have hu_pos : 1 ≤ u :=
    Nat.succ_le_of_lt (Finset.prod_pos fun q hq => pow_pos (Nat.prime_of_mem_primeFactors hq).pos _)
  have ha_pos : 1 ≤ a := ha_p.pos
  have hb_pos : 1 ≤ b := hb_p.pos
  have h1le : 1 ≤ 2 ^ 2 * a ^ 2 * b ^ 2 * u ^ 2 := by
    have h2 : 1 ≤ 2 ^ 2 := by norm_num
    have ha2 : 1 ≤ a ^ 2 := one_le_pow₀ ha_pos
    have hb2 : 1 ≤ b ^ 2 := one_le_pow₀ hb_pos
    have hu2 : 1 ≤ u ^ 2 := one_le_pow₀ hu_pos
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h2 ha2) hb2) hu2
  calc
    c ^ 5 < (2 * u) ^ 5 := hc5
    _ = 2 ^ 5 * u ^ 5 * 1 := by ring
    _ ≤ 2 ^ 5 * u ^ 5 * (2 ^ 2 * a ^ 2 * b ^ 2 * u ^ 2) := Nat.mul_le_mul_left _ h1le
    _ = 2 ^ 7 * a ^ 2 * b ^ 2 * u ^ 7 := by ring
