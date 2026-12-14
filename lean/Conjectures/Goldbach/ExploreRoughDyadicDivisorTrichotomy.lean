import Mathlib

private def Central (n : ℕ) (A U : ℝ) : Prop :=
  ∃ d ∈ Nat.divisors n, A ≤ (d : ℝ) ∧ (d : ℝ) ≤ U

private def Skew (n : ℕ) (B A U : ℝ) : Prop :=
  ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p * q ∧
    B ≤ (p : ℝ) ∧ (p : ℝ) < A ∧ U < (q : ℝ)

private theorem combineCases {P C S : Prop}
    (disjointPrime : S → ¬P) (disjointCentral : S → ¬C)
    (exhaust : ¬P → ¬C → S) :
    (P ∧ ¬(¬P ∧ C) ∧ ¬S) ∨ (¬P ∧ (¬P ∧ C) ∧ ¬S) ∨
      (¬P ∧ ¬(¬P ∧ C) ∧ S) := by
  classical
  by_cases hp : P
  · exact Or.inl ⟨hp, fun h => h.1 hp, fun hs => disjointPrime hs hp⟩
  by_cases hc : C
  · exact Or.inr (Or.inl ⟨hp, ⟨hp, hc⟩, fun hs => disjointCentral hs hc⟩)
  exact Or.inr (Or.inr ⟨hp, fun h => hc h.2, exhaust hp hc⟩)

private theorem primeDisjoint {n : ℕ} {B A U : ℝ} (h : Skew n B A U) : ¬ n.Prime := by
  obtain ⟨p, q, hp, hq, rfl, _, _, _⟩ := h
  simp [Nat.prime_mul_iff, hp.ne_one, hq.ne_one]

private theorem centralDisjoint {n : ℕ} {B A U : ℝ} (h : Skew n B A U) :
    ¬ Central n A U := by
  obtain ⟨p, q, _, hq, heq, _, hpA, hUq⟩ := h
  rintro ⟨d, hd, hAd, hdU⟩
  obtain ⟨k, hk⟩ := (Nat.mem_divisors.mp hd).1
  have hdq : d < q := by exact_mod_cast hdU.trans_lt hUq
  have hpd : p < d := by exact_mod_cast hpA.trans_le hAd
  have hdiv : q ∣ d * k := by rw [← hk, heq]; exact dvd_mul_left _ _
  rcases hq.dvd_mul.mp hdiv with hqd | hqk
  · have := Nat.le_of_dvd (by omega : 0 < d) hqd
    omega
  · have hkpos : 0 < k := by
      by_contra! hz
      have hk0 : k = 0 := by omega
      simp [hk0] at hk
      have := (Nat.mem_divisors.mp hd).2
      contradiction
    have hle := Nat.le_of_dvd hkpos hqk
    have hlt := Nat.mul_lt_mul_of_pos_right hpd hq.pos
    have hweak := Nat.mul_le_mul_left d hle
    omega

private theorem splitSmall {n : ℕ} (hn : 2 ≤ n) (h : ¬ n.Prime) :
    ∃ p m : ℕ, p.Prime ∧ n = p * m ∧ p ≤ m := by
  refine ⟨n.minFac, n / n.minFac, Nat.minFac_prime (by omega), ?_,
    Nat.minFac_le_div (by omega) h⟩
  rw [Nat.mul_comm, Nat.div_mul_cancel (Nat.minFac_dvd n)]

private theorem findSkew (N n : ℕ) (B A : ℝ) (hN : 8 ≤ N) (hn : N ≤ n)
    (htop : n ≤ 2 * N - 2) (hB : 2 ≤ B) (hBA : B ≤ A) (hAB : A ≤ B^2)
    (hsquare : A^2 ≤ (N : ℝ)) (hcube : A^3 ≤ 2 * (N : ℝ))
    (rough : ∀ r : ℕ, r.Prime → r ∣ n → B ≤ (r : ℝ))
    (hcomp : ¬ n.Prime) (hmiss : ¬ Central n A (2 * (N : ℝ) / A)) :
    Skew n B A (2 * (N : ℝ) / A) := by
  have hA : 0 < A := by linarith
  have hB0 : 0 ≤ B := by linarith
  have npos : n ≠ 0 := by omega
  have nlo : (N : ℝ) ≤ n := by exact_mod_cast hn
  have nhi : (n : ℝ) ≤ 2 * (N : ℝ) := by
    exact_mod_cast (show n ≤ 2 * N by omega)
  have miss (d : ℕ) (hd : d ∣ n) (hl : A ≤ (d : ℝ)) (hu : (d : ℝ) * A ≤ 2 * N) :
      False := hmiss ⟨d, Nat.mem_divisors.mpr ⟨hd, npos⟩, hl, (le_div_iff₀ hA).2 hu⟩
  obtain ⟨p, m, hp, hpm, hle⟩ := splitSmall (by omega : 2 ≤ n) hcomp
  have pd : p ∣ n := ⟨m, hpm⟩
  have md : m ∣ n := by rw [hpm]; exact dvd_mul_left _ _
  have pB := rough p hp pd
  have hm2 : 2 ≤ m := hp.two_le.trans hle
  have nm : (n : ℝ) = (p : ℝ) * (m : ℝ) := by exact_mod_cast hpm
  have pm : (p : ℝ) ≤ m := by exact_mod_cast hle
  have mA : A ≤ (m : ℝ) := by
    by_contra! hh
    have hl := mul_self_lt_mul_self (Nat.cast_nonneg m : (0 : ℝ) ≤ m) hh
    nlinarith [mul_le_mul_of_nonneg_right pm (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have pA : (p : ℝ) < A := by
    by_contra! hh
    exact miss p pd hh (calc
      (p : ℝ) * A ≤ p * (m : ℝ) := mul_le_mul_of_nonneg_left mA (Nat.cast_nonneg _)
      _ ≤ 2 * N := nm ▸ nhi)
  have mU : 2 * (N : ℝ) / A < (m : ℝ) := by
    by_contra! hh
    exact miss m md mA ((le_div_iff₀ hA).1 hh)
  refine ⟨p, m, hp, ?_, hpm, pB, pA, mU⟩
  by_contra mc
  obtain ⟨q, r, hq, heq, hqr⟩ := splitSmall hm2 mc
  have qd : q ∣ n := dvd_trans (show q ∣ m from ⟨r, heq⟩) md
  have qB := rough q hq qd
  have qm : (m : ℝ) = (q : ℝ) * (r : ℝ) := by exact_mod_cast heq
  have qr : (q : ℝ) ≤ r := by exact_mod_cast hqr
  by_cases hqA : A ≤ (q : ℝ)
  · apply miss q qd hqA
    calc
      (q : ℝ) * A ≤ q * (r : ℝ) := mul_le_mul_of_nonneg_left (hqA.trans qr) (Nat.cast_nonneg _)
      _ = m := qm.symm
      _ ≤ n := by exact_mod_cast Nat.le_of_dvd (by omega : 0 < n) md
      _ ≤ 2 * N := nhi
  · have dpq : p * q ∣ n := ⟨r, by rw [hpm, heq, Nat.mul_assoc]⟩
    apply miss (p*q) dpq
    · push_cast
      calc
        A ≤ B^2 := hAB
        _ = B * B := by ring
        _ ≤ (p : ℝ) * (q : ℝ) := mul_le_mul pB qB hB0 (Nat.cast_nonneg _)
    · push_cast
      have hprod : (p : ℝ) * (q : ℝ) ≤ A * A :=
        mul_le_mul pA.le (le_of_not_ge hqA) (Nat.cast_nonneg _) hA.le
      calc
        (p : ℝ) * (q : ℝ) * A ≤ (A*A)*A := mul_le_mul_of_nonneg_right hprod hA.le
        _ = A^3 := by ring
        _ ≤ 2 * N := hcube

theorem Conjectures.Goldbach.ExploreRoughDyadicDivisorTrichotomy : (letI := Classical.propDecidable;
∀ (N n : ℕ) (B A : ℝ),
  8 ≤ N → N ≤ n → n ≤ 2 * N - 2 →
  2 ≤ B → B ≤ A → A ≤ B ^ 2 → A ^ 2 ≤ (N : ℝ) → A ^ 3 ≤ 2 * (N : ℝ) →
  (∀ r : ℕ, Nat.Prime r → r ∣ n → B ≤ (r : ℝ)) →
  (let c₁ : Prop := Nat.Prime n;
   let c₂ : Prop := ¬ Nat.Prime n ∧
     ∃ d ∈ Nat.divisors n, A ≤ (d : ℝ) ∧ (d : ℝ) ≤ (2 * (N : ℝ)) / A;
   let c₃ : Prop := ∃ p₁ p₂ : ℕ,
     Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ n = p₁ * p₂ ∧
     B ≤ (p₁ : ℝ) ∧ (p₁ : ℝ) < A ∧ (2 * (N : ℝ)) / A < (p₂ : ℝ);
   (c₁ ∧ ¬ c₂ ∧ ¬ c₃) ∨ (¬ c₁ ∧ c₂ ∧ ¬ c₃) ∨ (¬ c₁ ∧ ¬ c₂ ∧ c₃))) := by
  classical
  intro N n B A hN hn htop hB hBA hAB hsquare hcube hrough
  apply combineCases (P := Nat.Prime n) (C := Central n A (2 * (N : ℝ) / A))
    (S := Skew n B A (2 * (N : ℝ) / A))
  · exact primeDisjoint
  · exact centralDisjoint
  · exact findSkew N n B A hN hn htop hB hBA hAB hsquare hcube hrough

