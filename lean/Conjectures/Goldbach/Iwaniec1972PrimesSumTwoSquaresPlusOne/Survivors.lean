import Mathlib

/- Factor parity and decomposition adapted from TwoGaussianNormPrimeExceptions,
   Goldbach repository, Apache-2.0. -/

namespace IwaniecShift

/-- Helper: `Nat.mod n m` equals `n` mod `m` in arithmetic form. -/
private lemma natMod_eq_sub_mul_div (n m : ℕ) : Nat.mod n m + m * (n / m) = n :=
  Nat.mod_add_div n m

private lemma natMod_lt (n : ℕ) {m : ℕ} (hm : 0 < m) : Nat.mod n m < m :=
  Nat.mod_lt n hm

/-- Product of a list of numbers congruent to 1 or 3 mod 4 tracks parity of the
count of elements congruent to 3 mod 4. -/
private lemma mod4_odd_prod_parity (l : List ℕ)
    (hodd : ∀ q ∈ l, Nat.mod q 4 = 1 ∨ Nat.mod q 4 = 3) :
    Nat.mod l.prod 4 = if Even (l.countP (fun q => decide (Nat.mod q 4 = 3))) then 1 else 3 := by
  induction l with
  | nil => simp; rfl
  | cons a t ih =>
    have ha := hodd a (by simp)
    have ht := ih (fun q hq => hodd q (by simp [hq]))
    simp only [List.prod_cons, List.countP_cons]
    have hmul : Nat.mod (a * t.prod) 4 = Nat.mod (Nat.mod a 4 * Nat.mod t.prod 4) 4 :=
      Nat.mul_mod a t.prod 4
    rw [hmul, ht]
    rcases ha with ha1 | ha3
    · rw [ha1]
      have hdec : decide (Nat.mod a 4 = 3) = false := by
        rw [decide_eq_false_iff_not]; omega
      by_cases he : Even (t.countP (fun q => decide (Nat.mod q 4 = 3)))
      · simp [he]
      · simp [he]
    · rw [ha3]
      by_cases he : Even (t.countP (fun q => decide (Nat.mod q 4 = 3)))
      · have hne : ¬ Even (t.countP (fun q => decide (Nat.mod q 4 = 3)) + 1) := by
          obtain ⟨k, hk⟩ := he
          intro ⟨j, hj⟩
          omega
        simp [he, hne]
      · have he1 : Even (t.countP (fun q => decide (Nat.mod q 4 = 3)) + 1) := by
          have ho := Nat.not_even_iff_odd.mp he
          obtain ⟨k, hk⟩ := ho
          exact ⟨k + 1, by omega⟩
        simp [he, he1]

/-- For an odd natural number congruent to 1 mod 4, the total multiplicity of prime factors
congruent to 3 mod 4 is even. -/
theorem even_three_mod_four_count {m : ℕ} (hm : Nat.mod m 4 = 1) :
    Even (m.primeFactorsList.countP (fun q => decide (Nat.mod q 4 = 3))) := by
  have hm0 : m ≠ 0 := by intro h; subst h; simp at hm
  have hprod : m.primeFactorsList.prod = m := Nat.prod_primeFactorsList hm0
  have hodd_m : Nat.mod m 2 = 1 := by
    have h1 := natMod_eq_sub_mul_div m 4
    have h2 := natMod_eq_sub_mul_div m 2
    have h3 := natMod_lt m (by norm_num : 0 < 2)
    omega
  have hmem : ∀ q ∈ m.primeFactorsList, Nat.mod q 4 = 1 ∨ Nat.mod q 4 = 3 := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactorsList hq
    have hqd : q ∣ m := Nat.dvd_of_mem_primeFactorsList hq
    have hq2 : q ≠ 2 := by
      intro h2
      subst h2
      have h20 : Nat.mod m 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hqd
      omega
    have hqodd : Odd q := hqp.odd_of_ne_two hq2
    obtain ⟨k, hk⟩ := hqodd
    have hq4 := natMod_eq_sub_mul_div q 4
    have hq4lt := natMod_lt q (by norm_num : 0 < 4)
    omega
  have hpar := mod4_odd_prod_parity m.primeFactorsList hmem
  rw [hprod, hm] at hpar
  by_contra hne
  rw [ite_eq_right hne] at hpar
  omega

/-- Product of a filtered sublist divides the product of the full list. -/
private lemma list_filter_prod_dvd (p : ℕ → Bool) (l : List ℕ) :
    (l.filter p).prod ∣ l.prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons, List.prod_cons]
    split_ifs
    · rw [List.prod_cons]
      exact mul_dvd_mul_left a ih
    · exact dvd_mul_of_dvd_right ih a

/-- Partitioning a list by a boolean predicate preserves the total product. -/
private lemma list_prod_eq_filter_mul_filter_not (p : ℕ → Bool) (l : List ℕ) :
    l.prod = (l.filter p).prod * (l.filter (fun x => !p x)).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.prod_cons, List.filter_cons]
    cases hpa : p a <;> simp [ih] <;> ring

/-- If a prime divides the product of a list of natural numbers, it divides some element. -/
private lemma prime_dvd_list_prod_exists {q : ℕ} (hq : q.Prime) :
    ∀ {l : List ℕ}, q ∣ l.prod → ∃ r ∈ l, q ∣ r := by
  intro l
  induction l with
  | nil =>
    intro hd
    simp at hd
    exact absurd hd hq.ne_one
  | cons a t ih =>
    intro hd
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with ha | ht
    · exact ⟨a, by simp, ha⟩
    · obtain ⟨r, hr, hqr⟩ := ih ht
      exact ⟨r, by simp [hr], hqr⟩

/-- If an integer `m ≡ 1 (mod 4)` has all prime factors `q ≡ 3 (mod 4)` at least `z` with
`m < z^4`, then either `m` is a sum of two squares, or `m = p₁ * p₂ * m₀` with `p₁ > p₂ ≥ z`
primes congruent to `3 mod 4` and every prime factor of `m₀` congruent to `1 mod 4`. -/
theorem two_squares_or_bad_semiprime {m z : ℕ} (hm4 : Nat.mod m 4 = 1)
    (hz : ∀ q ∈ m.primeFactors, Nat.mod q 4 = 3 → z ≤ q)
    (hbound : m < z ^ 4) :
    (∃ a b : ℕ, m = a ^ 2 + b ^ 2) ∨
      ∃ p₁ p₂ m₀ : ℕ, p₁.Prime ∧ p₂.Prime ∧
        Nat.mod p₁ 4 = 3 ∧ Nat.mod p₂ 4 = 3 ∧ z ≤ p₂ ∧ p₂ < p₁ ∧
        (∀ q ∈ m₀.primeFactors, Nat.mod q 4 = 1) ∧ m = p₁ * p₂ * m₀ := by
  have hm0 : m ≠ 0 := by intro h; subst h; simp at hm4
  have hprod : m.primeFactorsList.prod = m := Nat.prod_primeFactorsList hm0
  let pred : ℕ → Bool := fun q => decide (Nat.mod q 4 = 3)
  let L := m.primeFactorsList
  let L3 := L.filter pred
  let L1 := L.filter (fun q => !pred q)
  have hL3_len : L3.length = L.countP pred := by
    simp [L3, List.countP_eq_length_filter]
  have heven : Even L3.length := by
    rw [hL3_len]
    exact even_three_mod_four_count hm4
  have hL3_ge : ∀ q ∈ L3, z ≤ q := by
    intro q hq
    have hqL := (List.mem_filter.mp hq).1
    have hq3 : Nat.mod q 4 = 3 := of_decide_eq_true (List.mem_filter.mp hq).2
    have hqp : q.Prime := Nat.prime_of_mem_primeFactorsList hqL
    have hqd : q ∣ m := Nat.dvd_of_mem_primeFactorsList hqL
    exact hz q (Nat.mem_primeFactors.mpr ⟨hqp, hqd, hm0⟩) hq3
  have hL3_prod_dvd : L3.prod ∣ m := by
    rw [← hprod]
    exact list_filter_prod_dvd pred L
  have hL3_prod_le : L3.prod ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hL3_prod_dvd
  have hz_pow_le : z ^ L3.length ≤ L3.prod := by
    have aux : ∀ l : List ℕ, (∀ q ∈ l, z ≤ q) → z ^ l.length ≤ l.prod := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.length_cons, pow_succ', List.prod_cons]
        exact Nat.mul_le_mul (hl a (by simp)) (ih (fun q hq => hl q (by simp [hq])))
    exact aux L3 hL3_ge
  have hlen_lt4 : L3.length < 4 := by
    by_contra hge
    have hge' : 4 ≤ L3.length := Nat.le_of_not_lt hge
    have hz1 : 1 ≤ z := by
      by_contra hz0
      have : z = 0 := by omega
      subst this
      simp at hbound
    have h4 : z ^ 4 ≤ z ^ L3.length := Nat.pow_le_pow_right hz1 hge'
    omega
  have hcases : L3.length = 0 ∨ L3.length = 2 := by
    obtain ⟨k, hk⟩ := heven
    omega
  rcases hcases with hlen0 | hlen2
  · left
    rw [Nat.eq_sq_add_sq_iff]
    intro q hq hq3
    have hqL : q ∈ L := (Nat.mem_primeFactorsList hm0).mpr ⟨Nat.prime_of_mem_primeFactors hq,
      Nat.dvd_of_mem_primeFactors hq⟩
    have hqL3 : q ∈ L3 := List.mem_filter.mpr ⟨hqL, decide_eq_true hq3⟩
    have hlen_pos : 0 < L3.length := List.length_pos_of_mem hqL3
    omega
  · obtain ⟨a, b, hL3_eq⟩ : ∃ a b : ℕ, L3 = [a, b] := by
      cases hL : L3 with
      | nil => simp [hL] at hlen2
      | cons x xs =>
        cases hxs : xs with
        | nil => simp [hL, hxs] at hlen2
        | cons y ys =>
          cases ys with
          | nil => exact ⟨x, y, rfl⟩
          | cons z' zs => simp [hL, hxs] at hlen2
    have ha_mem : a ∈ L3 := by rw [hL3_eq]; simp
    have hb_mem : b ∈ L3 := by rw [hL3_eq]; simp
    have ha_L : a ∈ L := (List.mem_filter.mp ha_mem).1
    have hb_L : b ∈ L := (List.mem_filter.mp hb_mem).1
    have ha_3 : Nat.mod a 4 = 3 := of_decide_eq_true (List.mem_filter.mp ha_mem).2
    have hb_3 : Nat.mod b 4 = 3 := of_decide_eq_true (List.mem_filter.mp hb_mem).2
    have ha_p : a.Prime := Nat.prime_of_mem_primeFactorsList ha_L
    have hb_p : b.Prime := Nat.prime_of_mem_primeFactorsList hb_L
    have ha_z : z ≤ a := hL3_ge a ha_mem
    have hb_z : z ≤ b := hL3_ge b hb_mem
    have hmul_eq : m = a * b * L1.prod := by
      have h1 : L.prod = L3.prod * L1.prod := list_prod_eq_filter_mul_filter_not pred L
      rw [hprod, hL3_eq] at h1
      simpa [mul_assoc] using h1
    have hL1_mod1 : ∀ q ∈ L1.prod.primeFactors, Nat.mod q 4 = 1 := by
      intro q hq
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hqd : q ∣ L1.prod := Nat.dvd_of_mem_primeFactors hq
      have hqL1 : q ∈ L1 := by
        obtain ⟨r, hrL1, hqr⟩ := prime_dvd_list_prod_exists hqp hqd
        have hrL : r ∈ L := (List.mem_filter.mp hrL1).1
        have hrp : r.Prime := Nat.prime_of_mem_primeFactorsList hrL
        have heq : q = r := (Nat.prime_dvd_prime_iff_eq hqp hrp).mp hqr
        exact heq ▸ hrL1
      have hqL : q ∈ L := (List.mem_filter.mp hqL1).1
      have hqne3 : Nat.mod q 4 ≠ 3 := by
        have hf := (List.mem_filter.mp hqL1).2
        simp [pred] at hf
        exact hf
      have hq2 : q ≠ 2 := by
        intro h2
        subst h2
        have h2m : 2 ∣ m := Nat.dvd_of_mem_primeFactorsList hqL
        have h2m0 : Nat.mod m 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h2m
        have h1 := natMod_eq_sub_mul_div m 4
        have h2 := natMod_eq_sub_mul_div m 2
        omega
      have hqodd : Odd q := hqp.odd_of_ne_two hq2
      obtain ⟨k, hk⟩ := hqodd
      have hq4 := natMod_eq_sub_mul_div q 4
      have hq4lt := natMod_lt q (by norm_num : 0 < 4)
      omega
    by_cases hab : a = b
    · left
      subst hab
      have hL1_sq : ∃ x y : ℕ, L1.prod = x ^ 2 + y ^ 2 := by
        rw [Nat.eq_sq_add_sq_iff]
        intro q hq hq3
        have h1 := hL1_mod1 q hq
        change Nat.mod q 4 = 3 at hq3
        omega
      have ha2 : ∃ x y : ℕ, a * a = x ^ 2 + y ^ 2 := ⟨a, 0, by ring⟩
      obtain ⟨x1, y1, h1⟩ := ha2
      obtain ⟨x2, y2, h2⟩ := hL1_sq
      rw [hmul_eq]
      exact Nat.sq_add_sq_mul h1 h2
    · right
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨b, a, L1.prod, hb_p, ha_p, hb_3, ha_3, ha_z, hlt, hL1_mod1, by rw [hmul_eq]; ring⟩
      · exact ⟨a, b, L1.prod, ha_p, hb_p, ha_3, hb_3, hb_z, hgt, hL1_mod1, hmul_eq⟩

/-- A prime left by the sieve either has the required representation or supplies
two distinct inert prime factors and a cofactor supported on split primes. -/
theorem sifted_cases {N z p : ℕ} (hpN : p ≤ N) (hp8 : p % 8 = 3)
    (hz : ∀ q ∈ ((p - 1) / 2).primeFactors, q % 4 = 3 → z ≤ q)
    (hbound : N / 2 < z ^ 4) :
    (∃ a b : ℕ, a ^ 2 + b ^ 2 + 1 = p) ∨
    ∃ k q r : ℕ, q.Prime ∧ r.Prime ∧ q % 4 = 3 ∧ r % 4 = 3 ∧
      z ≤ q ∧ q < r ∧ (∀ t ∈ k.primeFactors, t % 4 = 1) ∧
      p = 2 * k * q * r + 1 ∧ k * z ^ 2 ≤ N / 2 := by
  let m := (p - 1) / 2
  have hm : m % 4 = 1 := by dsimp [m]; omega
  have hp : p = 2*m+1 := by dsimp [m]; omega
  have hle : m ≤ N/2 := by omega
  rcases two_squares_or_bad_semiprime hm hz (hle.trans_lt hbound) with hgood | hbad
  · obtain ⟨x,y,hxy⟩ := hgood
    obtain ⟨a,b,h⟩ := Nat.sq_add_sq_mul (show 2 = (1 : ℕ)^2 + 1^2 by decide) hxy
    exact Or.inl ⟨a,b,by omega⟩
  · obtain ⟨r,q,k,hr,hq,hr3,hq3,hzq,hqr,hk,hprod⟩ := hbad
    refine Or.inr ⟨k,q,r,hq,hr,hq3,hr3,hzq,hqr,hk,?_,?_⟩
    · rw [hp,hprod]; ring
    · calc
        k*z^2 ≤ k*(q*r) := Nat.mul_le_mul_left _ (by rw [sq]; exact Nat.mul_le_mul hzq (hzq.trans hqr.le))
        _ = m := by rw [hprod]; ring
        _ ≤ N / 2 := hle

end IwaniecShift
