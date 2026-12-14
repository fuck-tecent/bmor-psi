import Mathlib

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators

/-- The exact Finset of primes up to X of the form a^2 + p^4 from the frozen statement. -/
noncomputable def primeA2PlusP4Set (X : ℕ) : Finset ℕ := by
  letI := Classical.propDecidable
  exact (Finset.Icc 2 X).filter (fun r : ℕ => Nat.Prime r ∧
    ∃ a p : ℕ, a ≥ 1 ∧ Nat.Prime p ∧ a ^ 2 + p ^ 4 = r)

/-- All pairs (a, p) with a >= 1 even, p an odd prime, gcd(a, p) = 1, and a^2 + p^4 <= X. -/
noncomputable def oddPrimePairs (X : ℕ) : Finset (ℕ × ℕ) := by
  letI := Classical.propDecidable
  exact ((Finset.Icc 1 X) ×ˢ (Finset.Icc 3 X)).filter (fun ap =>
    Even ap.1 ∧ Nat.Prime ap.2 ∧ ap.2 ≠ 2 ∧ Nat.Coprime ap.1 ap.2 ∧
      ap.1 ^ 2 + ap.2 ^ 4 ≤ X)

/-- Subset of oddPrimePairs whose value a^2 + p^4 is prime. -/
noncomputable def primeOddPairs (X : ℕ) : Finset (ℕ × ℕ) := by
  letI := Classical.propDecidable
  exact (oddPrimePairs X).filter (fun ap => Nat.Prime (ap.1 ^ 2 + ap.2 ^ 4))

/-- Representation count of n as a^2 + p^4 from oddPrimePairs X. -/
noncomputable def repCount (X n : ℕ) : ℕ := by
  letI := Classical.propDecidable
  exact ((oddPrimePairs X).filter (fun ap => ap.1 ^ 2 + ap.2 ^ 4 = n)).card

/-- Sifted integers in [2, X] having no prime factor strictly less than z. -/
noncomputable def siftSet (X z : ℕ) : Finset ℕ := by
  letI := Classical.propDecidable
  exact (Finset.Icc 2 X).filter (fun n => ∀ q : ℕ, Nat.Prime q → q < z → ¬ q ∣ n)

/-- A square of a natural number is never prime. -/
lemma not_prime_sq (n : ℕ) : ¬ Nat.Prime (n ^ 2) := by
  intro hp
  have h0 : n ≠ 0 := by
    intro h; subst h; norm_num at hp
  have h1 : n ≠ 1 := by
    intro h; subst h; norm_num at hp
  have h2 : 2 ≤ n := by omega
  rcases hp.eq_one_or_self_of_dvd n ⟨n, by ring⟩ with h | h
  · exact h1 h
  · nlinarith

/-- Elementary uniqueness of representation of a prime as a sum of two natural squares. -/
theorem prime_sum_two_sq_unique {r a b c d : ℕ} (hr : Nat.Prime r)
    (h1 : a ^ 2 + b ^ 2 = r) (h2 : c ^ 2 + d ^ 2 = r) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have ha0 : a ≠ 0 := by
    intro h; subst h; simp only [zero_pow (by norm_num : 2 ≠ 0), zero_add] at h1
    exact not_prime_sq b (h1.symm ▸ hr)
  have hb0 : b ≠ 0 := by
    intro h; subst h; simp only [zero_pow (by norm_num : 2 ≠ 0), add_zero] at h1
    exact not_prime_sq a (h1.symm ▸ hr)
  have hc0 : c ≠ 0 := by
    intro h; subst h; simp only [zero_pow (by norm_num : 2 ≠ 0), zero_add] at h2
    exact not_prime_sq d (h2.symm ▸ hr)
  have hd0 : d ≠ 0 := by
    intro h; subst h; simp only [zero_pow (by norm_num : 2 ≠ 0), add_zero] at h2
    exact not_prime_sq c (h2.symm ▸ hr)
  have h1z : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = (r : ℤ) := by exact_mod_cast h1
  have h2z : (c : ℤ) ^ 2 + (d : ℤ) ^ 2 = (r : ℤ) := by exact_mod_cast h2
  have hprod : ((a : ℤ) * d - (b : ℤ) * c) * ((a : ℤ) * d + (b : ℤ) * c) =
      (r : ℤ) * ((a : ℤ) ^ 2 - (c : ℤ) ^ 2) := by
    nlinarith
  have hprime_z : Prime (r : ℤ) := Nat.prime_iff_prime_int.mp hr
  have hdvd : (r : ℤ) ∣ ((a : ℤ) * d - (b : ℤ) * c) * ((a : ℤ) * d + (b : ℤ) * c) :=
    ⟨(a : ℤ) ^ 2 - (c : ℤ) ^ 2, hprod⟩
  rcases hprime_z.dvd_or_dvd hdvd with hsub | hadd
  · left
    have hbrah : ((a : ℤ) * c + (b : ℤ) * d) ^ 2 + ((a : ℤ) * d - (b : ℤ) * c) ^ 2 =
        (r : ℤ) ^ 2 := by
      nlinarith
    rcases hsub with ⟨k, hk⟩
    have hpos : (0 : ℤ) < (a : ℤ) * c + (b : ℤ) * d := by positivity
    have hk0 : k = 0 := by
      by_contra hne
      have hk1 : (1 : ℤ) ≤ k ^ 2 := by
        rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
      have hsq : (r : ℤ) ^ 2 ≤ ((a : ℤ) * d - (b : ℤ) * c) ^ 2 := by
        rw [hk]
        nlinarith
      nlinarith
    have heq : (a : ℤ) * d = (b : ℤ) * c := by
      rw [hk0, mul_zero] at hk
      linarith
    have ha_eq_c : (a : ℤ) ^ 2 = (c : ℤ) ^ 2 := by
      have hmul : (a : ℤ) ^ 2 * (r : ℤ) = (c : ℤ) ^ 2 * (r : ℤ) := by
        calc (a : ℤ) ^ 2 * (r : ℤ)
            = (a : ℤ) ^ 2 * ((c : ℤ) ^ 2 + (d : ℤ) ^ 2) := by rw [h2z]
          _ = (a : ℤ) ^ 2 * (c : ℤ) ^ 2 + ((a : ℤ) * d) ^ 2 := by ring
          _ = (a : ℤ) ^ 2 * (c : ℤ) ^ 2 + ((b : ℤ) * c) ^ 2 := by rw [heq]
          _ = (c : ℤ) ^ 2 * ((a : ℤ) ^ 2 + (b : ℤ) ^ 2) := by ring
          _ = (c : ℤ) ^ 2 * (r : ℤ) := by rw [h1z]
      have hrpos : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne_zero
      exact mul_right_cancel₀ hrpos hmul
    have ha_eq_c_nat : a ^ 2 = c ^ 2 := by exact_mod_cast ha_eq_c
    have hac : a = c := Nat.pow_left_injective (by norm_num : 2 ≠ 0) ha_eq_c_nat
    have hb_eq_d_nat : b ^ 2 = d ^ 2 := by omega
    have hbd : b = d := Nat.pow_left_injective (by norm_num : 2 ≠ 0) hb_eq_d_nat
    exact ⟨hac, hbd⟩
  · right
    have hbrah : ((a : ℤ) * c - (b : ℤ) * d) ^ 2 + ((a : ℤ) * d + (b : ℤ) * c) ^ 2 =
        (r : ℤ) ^ 2 := by
      nlinarith
    rcases hadd with ⟨k, hk⟩
    have hpos : (0 : ℤ) < (a : ℤ) * d + (b : ℤ) * c := by positivity
    have hrpos : (0 : ℤ) < (r : ℤ) := by exact_mod_cast hr.pos
    have hkpos : (1 : ℤ) ≤ k := by nlinarith
    have hkle : k ≤ 1 := by
      by_contra hgt
      have h2k : (2 : ℤ) ≤ k := by omega
      have hle_rk : 2 * (r : ℤ) ≤ (r : ℤ) * k := by nlinarith
      have hsq : (2 * (r : ℤ)) ^ 2 ≤ ((a : ℤ) * d + (b : ℤ) * c) ^ 2 := by
        rw [hk]
        nlinarith
      nlinarith
    have hk1 : k = 1 := by linarith
    have heq : (a : ℤ) * c = (b : ℤ) * d := by
      rw [hk1, mul_one] at hk
      nlinarith
    have ha_eq_d : (a : ℤ) ^ 2 = (d : ℤ) ^ 2 := by
      have hmul : (a : ℤ) ^ 2 * (r : ℤ) = (d : ℤ) ^ 2 * (r : ℤ) := by
        calc (a : ℤ) ^ 2 * (r : ℤ)
            = (a : ℤ) ^ 2 * ((c : ℤ) ^ 2 + (d : ℤ) ^ 2) := by rw [h2z]
          _ = ((a : ℤ) * c) ^ 2 + (a : ℤ) ^ 2 * (d : ℤ) ^ 2 := by ring
          _ = ((b : ℤ) * d) ^ 2 + (a : ℤ) ^ 2 * (d : ℤ) ^ 2 := by rw [heq]
          _ = (d : ℤ) ^ 2 * ((a : ℤ) ^ 2 + (b : ℤ) ^ 2) := by ring
          _ = (d : ℤ) ^ 2 * (r : ℤ) := by rw [h1z]
      have hrne : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne_zero
      exact mul_right_cancel₀ hrne hmul
    have ha_eq_d_nat : a ^ 2 = d ^ 2 := by exact_mod_cast ha_eq_d
    have had : a = d := Nat.pow_left_injective (by norm_num : 2 ≠ 0) ha_eq_d_nat
    have hb_eq_c_nat : b ^ 2 = c ^ 2 := by omega
    have hbc : b = c := Nat.pow_left_injective (by norm_num : 2 ≠ 0) hb_eq_c_nat
    exact ⟨had, hbc⟩

/-- For even a and odd prime p, the representation of a prime r as a^2 + p^4 is unique. -/
theorem prime_odd_a2_plus_p4_unique {r a₁ p₁ a₂ p₂ : ℕ} (hr : Nat.Prime r)
    (ha₁ : Even a₁) (hp₂ : Nat.Prime p₂) (hp₂_odd : p₂ ≠ 2)
    (h1 : a₁ ^ 2 + p₁ ^ 4 = r) (h2 : a₂ ^ 2 + p₂ ^ 4 = r) :
    a₁ = a₂ ∧ p₁ = p₂ := by
  have h1' : a₁ ^ 2 + (p₁ ^ 2) ^ 2 = r := by
    calc a₁ ^ 2 + (p₁ ^ 2) ^ 2 = a₁ ^ 2 + p₁ ^ 4 := by ring
      _ = r := h1
  have h2' : a₂ ^ 2 + (p₂ ^ 2) ^ 2 = r := by
    calc a₂ ^ 2 + (p₂ ^ 2) ^ 2 = a₂ ^ 2 + p₂ ^ 4 := by ring
      _ = r := h2
  rcases prime_sum_two_sq_unique hr h1' h2' with ⟨ha, hp2⟩ | ⟨ha, _⟩
  · refine ⟨ha, ?_⟩
    nlinarith
  · exfalso
    have hodd_p₂ : Odd p₂ := hp₂.odd_of_ne_two hp₂_odd
    have hodd_sq : Odd (p₂ ^ 2) := hodd_p₂.pow
    rw [← ha] at hodd_sq
    exact (Nat.not_even_iff_odd.mpr hodd_sq) ha₁

/-- Basic arithmetic properties of a^2 + p^4 for (a, p) in oddPrimePairs X. -/
lemma oddPrimePairs_val_ge_85 {X a p : ℕ} (h : (a, p) ∈ oddPrimePairs X) :
    85 ≤ a ^ 2 + p ^ 4 := by
  simp only [oddPrimePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h
  rcases h with ⟨⟨⟨ha1, _⟩, ⟨hp3, _⟩⟩, ha_even, _, _, _, _⟩
  have ha2 : 2 ≤ a := by
    rcases ha_even with ⟨k, hk⟩
    omega
  have ha_sq : 4 ≤ a ^ 2 := by nlinarith
  have hp_sq : 9 ≤ p ^ 2 := by nlinarith
  have hp_4 : 81 ≤ p ^ 4 := by
    have hpow : p ^ 4 = (p ^ 2) ^ 2 := by ring
    rw [hpow]
    nlinarith
  omega

lemma oddPrimePairs_val_mod_four {X a p : ℕ} (h : (a, p) ∈ oddPrimePairs X) :
    (a ^ 2 + p ^ 4) % 4 = 1 := by
  simp only [oddPrimePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h
  rcases h with ⟨_, ha_even, hp_prime, hp_ne2, _, _⟩
  rcases ha_even with ⟨k, hk⟩
  have hp_odd : Odd p := hp_prime.odd_of_ne_two hp_ne2
  rcases hp_odd with ⟨m, hm⟩
  have hval : a ^ 2 + p ^ 4 = 4 * (k ^ 2 + 4 * m ^ 4 + 8 * m ^ 3 + 6 * m ^ 2 + 2 * m) + 1 := by
    rw [hk, hm]
    ring
  omega

lemma oddPrimePairs_val_odd {X a p : ℕ} (h : (a, p) ∈ oddPrimePairs X) :
    Odd (a ^ 2 + p ^ 4) := by
  have hm := oddPrimePairs_val_mod_four h
  rw [Nat.odd_iff]
  omega

lemma oddPrimePairs_val_le {X a p : ℕ} (h : (a, p) ∈ oddPrimePairs X) :
    a ^ 2 + p ^ 4 ≤ X := by
  simp only [oddPrimePairs, Finset.mem_filter] at h
  exact h.2.2.2.2.2

/-- Every prime divisor of a^2 + p^4 for (a, p) in oddPrimePairs X is congruent to 1 mod 4. -/
lemma oddPrimePairs_prime_dvd_mod_four {X a p q : ℕ}
    (h : (a, p) ∈ oddPrimePairs X) (hq : Nat.Prime q) (hdvd : q ∣ a ^ 2 + p ^ 4) :
    q % 4 = 1 := by
  have hodd_val := oddPrimePairs_val_odd h
  have hq_ne2 : q ≠ 2 := by
    intro h2
    subst h2
    have heven : Even (a ^ 2 + p ^ 4) := even_iff_two_dvd.mpr hdvd
    exact (Nat.not_even_iff_odd.mpr hodd_val) heven
  have hq_odd : Odd q := hq.odd_of_ne_two hq_ne2
  simp only [oddPrimePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h
  rcases h with ⟨_, _, _, _, hcop, _⟩
  have hq_ndvd_p : ¬ q ∣ p := by
    intro hqp
    have hqp4 : q ∣ p ^ 4 := dvd_pow hqp (by norm_num)
    have hqa2 : q ∣ a ^ 2 := (Nat.dvd_add_left hqp4).mp hdvd
    have hqa : q ∣ a := hq.dvd_of_dvd_pow hqa2
    have hq1 : q ∣ Nat.gcd a p := Nat.dvd_gcd hqa hqp
    rw [hcop] at hq1
    exact hq.not_dvd_one hq1
  have : Fact (Nat.Prime q) := ⟨hq⟩
  have hp_ne0 : ((p ^ 2 : ℕ) : ZMod q) ≠ 0 := by
    intro hz
    rw [ZMod.natCast_eq_zero_iff] at hz
    exact hq_ndvd_p (hq.dvd_of_dvd_pow hz)
  have hsum0 : ((a : ZMod q) ^ 2 + ((p ^ 2 : ℕ) : ZMod q) ^ 2) = 0 := by
    have hcast : ((a ^ 2 + p ^ 4 : ℕ) : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff (a ^ 2 + p ^ 4) q).mpr hdvd
    push_cast at hcast ⊢
    convert hcast using 1
    ring
  have hsq : ((a : ZMod q) * ((p ^ 2 : ℕ) : ZMod q)⁻¹) ^ 2 = -1 := by
    have h1 : (a : ZMod q) ^ 2 = -(((p ^ 2 : ℕ) : ZMod q) ^ 2) := eq_neg_of_add_eq_zero_left hsum0
    calc ((a : ZMod q) * ((p ^ 2 : ℕ) : ZMod q)⁻¹) ^ 2
        = (a : ZMod q) ^ 2 * (((p ^ 2 : ℕ) : ZMod q) ^ 2)⁻¹ := by ring
      _ = -(((p ^ 2 : ℕ) : ZMod q) ^ 2) * (((p ^ 2 : ℕ) : ZMod q) ^ 2)⁻¹ := by rw [h1]
      _ = -(((p ^ 2 : ℕ) : ZMod q) ^ 2 * (((p ^ 2 : ℕ) : ZMod q) ^ 2)⁻¹) := by ring
      _ = -1 := by
        rw [mul_inv_cancel₀ (pow_ne_zero 2 hp_ne0)]
  have hex : IsSquare (-1 : ZMod q) :=
    ⟨(a : ZMod q) * ((p ^ 2 : ℕ) : ZMod q)⁻¹, by rw [← sq]; exact hsq.symm⟩
  have hne3 : q % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := q)).mp hex
  rw [Nat.odd_iff] at hq_odd
  omega

/-- On prime values, repCount X n is at most 1. -/
lemma repCount_le_one_of_prime {X n : ℕ} (hn : Nat.Prime n) : repCount X n ≤ 1 := by
  unfold repCount
  rw [Finset.card_le_one]
  intro x hx y hy
  simp only [Finset.mem_filter] at hx hy
  rcases x with ⟨a₁, p₁⟩
  rcases y with ⟨a₂, p₂⟩
  have hx' := hx.1
  have hy' := hy.1
  simp only [oddPrimePairs, Finset.mem_filter] at hx' hy'
  have heq := prime_odd_a2_plus_p4_unique hn
    hx'.2.1 hy'.2.2.1 hy'.2.2.2.1
    hx.2 hy.2
  exact Prod.ext heq.1 heq.2

/-- If repCount X n >= 1 and n is prime, then n belongs to primeA2PlusP4Set X. -/
lemma mem_primeA2PlusP4Set_of_repCount_pos {X n : ℕ} (hn : Nat.Prime n)
    (hpos : 0 < repCount X n) : n ∈ primeA2PlusP4Set X := by
  unfold repCount at hpos
  obtain ⟨⟨a, p⟩, hap⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_filter] at hap
  have hmem := hap.1
  have heq : a ^ 2 + p ^ 4 = n := hap.2
  have hle : n ≤ X := heq ▸ oddPrimePairs_val_le hmem
  have hge : 2 ≤ n := hn.two_le
  simp only [oddPrimePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hmem
  unfold primeA2PlusP4Set
  simp only [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨hge, hle⟩, hn, a, p, hmem.1.1.1, hmem.2.2.1, heq⟩

/-- Fundamental counting inequality: sum of repCount over primes <= X is bounded by
the cardinality of primeA2PlusP4Set X. -/
theorem sum_repCount_primes_le_card (X : ℕ) :
    (∑ n ∈ (Finset.Icc 2 X).filter Nat.Prime, repCount X n) ≤ (primeA2PlusP4Set X).card := by
  have hsub : ((Finset.Icc 2 X).filter (fun n => Nat.Prime n ∧ 0 < repCount X n)) ⊆
      primeA2PlusP4Set X := by
    intro n hn
    simp only [Finset.mem_filter] at hn
    exact mem_primeA2PlusP4Set_of_repCount_pos hn.2.1 hn.2.2
  calc
    (∑ n ∈ (Finset.Icc 2 X).filter Nat.Prime, repCount X n)
        = ∑ n ∈ (Finset.Icc 2 X).filter (fun n => Nat.Prime n ∧ 0 < repCount X n),
            repCount X n := by
          symm
          apply Finset.sum_subset
          · intro n hn
            simp only [Finset.mem_filter] at hn ⊢
            exact ⟨hn.1, hn.2.1⟩
          · intro n hn hnot
            simp only [Finset.mem_filter] at hn hnot
            have h0 : ¬ 0 < repCount X n := fun hpos => hnot ⟨hn.1, hn.2, hpos⟩
            omega
    _ ≤ ∑ _n ∈ (Finset.Icc 2 X).filter (fun n => Nat.Prime n ∧ 0 < repCount X n), 1 := by
          apply Finset.sum_le_sum
          intro n hn
          simp only [Finset.mem_filter] at hn
          exact repCount_le_one_of_prime hn.2.1
    _ = ((Finset.Icc 2 X).filter (fun n => Nat.Prime n ∧ 0 < repCount X n)).card := by
          simp
    _ ≤ (primeA2PlusP4Set X).card := Finset.card_le_card hsub

/-- Every element of siftSet X (Nat.sqrt X + 1) is prime. -/
lemma mem_siftSet_sqrt_is_prime {X n : ℕ} (hn : n ∈ siftSet X (Nat.sqrt X + 1)) :
    Nat.Prime n := by
  simp only [siftSet, Finset.mem_filter, Finset.mem_Icc] at hn
  rcases hn with ⟨⟨hn2, hnX⟩, hsift⟩
  by_contra hnot
  have hmin_prime : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
  have hmin_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnot
  have hmin_le : n.minFac ≤ Nat.sqrt X := by
    rw [Nat.le_sqrt]
    nlinarith
  have hmin_lt : n.minFac < Nat.sqrt X + 1 := Nat.lt_succ_of_le hmin_le
  exact hsift n.minFac hmin_prime hmin_lt (Nat.minFac_dvd n)

/-- Sifting reduction: sum of repCount over siftSet X (Nat.sqrt X + 1) is at most
the cardinality of primeA2PlusP4Set X. -/
theorem sum_repCount_siftSet_le_card (X : ℕ) :
    (∑ n ∈ siftSet X (Nat.sqrt X + 1), repCount X n) ≤ (primeA2PlusP4Set X).card := by
  calc
    (∑ n ∈ siftSet X (Nat.sqrt X + 1), repCount X n)
        ≤ ∑ n ∈ (Finset.Icc 2 X).filter Nat.Prime, repCount X n := by
          apply Finset.sum_le_sum_of_subset
          intro n hn
          have hp := mem_siftSet_sqrt_is_prime hn
          simp only [siftSet, Finset.mem_filter, Finset.mem_Icc] at hn
          simp only [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨hn.1, hp⟩
    _ ≤ (primeA2PlusP4Set X).card := sum_repCount_primes_le_card X

/-- Reduction from a real lower bound on the sifted sum to the exact frozen theorem statement. -/
theorem main_reduction_from_sifted_sum
    (h : ∃ c : ℝ, c > 0 ∧ ∃ X₀ : ℕ, X₀ ≥ 3 ∧ ∀ X : ℕ, X ≥ X₀ →
      (∑ n ∈ siftSet X (Nat.sqrt X + 1), (repCount X n : ℝ))
        ≥ c * (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 2) :
    letI := Classical.propDecidable;
    ∃ c : ℝ, c > 0 ∧ ∃ X₀ : ℕ, X₀ ≥ 3 ∧ ∀ X : ℕ, X ≥ X₀ →
      ((((Finset.Icc 2 X).filter (fun r : ℕ => Nat.Prime r ∧
        ∃ a p : ℕ, a ≥ 1 ∧ Nat.Prime p ∧ a ^ 2 + p ^ 4 = r)).card : ℝ)
        ≥ c * (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 2) := by
  let _ := Classical.propDecidable
  rcases h with ⟨c, hc, X₀, hX₀, hbound⟩
  refine ⟨c, hc, X₀, hX₀, fun X hX => ?_⟩
  have hle_nat := sum_repCount_siftSet_le_card X
  have hle_real : (∑ n ∈ siftSet X (Nat.sqrt X + 1), (repCount X n : ℝ)) ≤
      ((primeA2PlusP4Set X).card : ℝ) := by
    exact_mod_cast hle_nat
  have hcard_eq : (primeA2PlusP4Set X).card =
      ((Finset.Icc 2 X).filter (fun r : ℕ => Nat.Prime r ∧
        ∃ a p : ℕ, a ≥ 1 ∧ Nat.Prime p ∧ a ^ 2 + p ^ 4 = r)).card := by
    rfl
  rw [← hcard_eq]
  linarith [hbound X hX]

/-- Total sum of repCount X n over [2, X] equals (oddPrimePairs X).card. -/
theorem sum_repCount_Icc_eq_card (X : ℕ) :
    (∑ n ∈ Finset.Icc 2 X, repCount X n) = (oddPrimePairs X).card := by
  unfold repCount
  rw [← Finset.card_biUnion]
  · congr 1
    ext ap
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨n, _, hap, _⟩
      exact hap
    · intro hap
      refine ⟨ap.1 ^ 2 + ap.2 ^ 4, ⟨?_, oddPrimePairs_val_le hap⟩, hap, rfl⟩
      have h85 := oddPrimePairs_val_ge_85 hap
      omega
  · intro m _ n _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro ap hm hn
    simp only [Finset.mem_filter] at hm hn
    exact hne (hm.2.symm.trans hn.2)

/-- Divisibility sum identity: sum of repCount X n over multiples of d in [2, X]
equals the count of pairs (a, p) in oddPrimePairs X with d dividing a^2 + p^4. -/
theorem sum_repCount_dvd (X d : ℕ) :
    (∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), repCount X n) =
      ((oddPrimePairs X).filter (fun ap => d ∣ ap.1 ^ 2 + ap.2 ^ 4)).card := by
  unfold repCount
  rw [← Finset.card_biUnion]
  · congr 1
    ext ap
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨n, ⟨_, hdn⟩, hap, hval⟩
      exact ⟨hap, hval ▸ hdn⟩
    · rintro ⟨hap, hd⟩
      refine ⟨ap.1 ^ 2 + ap.2 ^ 4, ⟨⟨?_, oddPrimePairs_val_le hap⟩, hd⟩, hap, rfl⟩
      have h85 := oddPrimePairs_val_ge_85 hap
      omega
  · intro m _ n _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro ap hm hn
    simp only [Finset.mem_filter] at hm hn
    exact hne (hm.2.symm.trans hn.2)

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
