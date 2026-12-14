import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIEstimate

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators

/-!
# Model Comparison Sequence for Friedlander-Iwaniec (1998)

We define the multiplicative weight `fiModelWeight n`:
  fiModelWeight n = 2^(omega(n)) if n >= 1 and every prime factor p | n satisfies p % 4 = 1,
                    and 0 otherwise.
This is the number of primitive representations of odd `n` as `x^2 + y^2` with `x, y >= 1`.
It satisfies:
1. Exact local density `fiLocalDensity d = prod_{p|d} rho(p) / (p + 1)` on odd squarefree `d`,
   matching `fiOddRep` identically.
2. Exact convolution identity via `chi4` and `r1Odd`, yielding
   `sum_{n <= Y, d | n} fiModelWeight n = fiLocalDensity d * (Y / pi) + O(rho(d) * tau(d) * sqrt(Y / d) * (log Y + 1))`.
-/

/-- Multiplicative model weight matching `fiLocalDensity`:
`2^(omega(n))` if `n >= 1` and all prime factors of `n` are `1 mod 4`, else `0`. -/
def fiModelWeight (n : ℕ) : ℕ :=
  if n = 0 then 0
  else if ∀ q ∈ n.primeFactors, q % 4 = 1 then 2 ^ n.primeFactors.card
  else 0

lemma fiModelWeight_zero : fiModelWeight 0 = 0 := by simp [fiModelWeight]

lemma fiModelWeight_one : fiModelWeight 1 = 1 := by simp [fiModelWeight]

lemma fiModelWeight_eq_zero_of_even {n : ℕ} (hn : 2 ∣ n) : fiModelWeight n = 0 := by
  by_cases hn0 : n = 0
  · subst hn0; exact fiModelWeight_zero
  · unfold fiModelWeight
    rw [if_neg hn0]
    have hnot : ¬ ∀ q ∈ n.primeFactors, q % 4 = 1 := by
      intro hall
      have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hn, hn0⟩
      have := hall 2 h2mem
      omega
    rw [if_neg hnot]

lemma fiModelWeight_prime_pow {p k : ℕ} (hp : Nat.Prime p) (hk : 1 ≤ k) :
    fiModelWeight (p ^ k) = if p % 4 = 1 then 2 else 0 := by
  have hne : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  have hk0 : k ≠ 0 := by omega
  unfold fiModelWeight
  rw [if_neg hne, Nat.primeFactors_pow p hk0, hp.primeFactors]
  simp only [Finset.mem_singleton, forall_eq, Finset.card_singleton, pow_one]

lemma fiModelWeight_prime {p : ℕ} (hp : Nat.Prime p) :
    fiModelWeight p = if p % 4 = 1 then 2 else 0 := by
  simpa using fiModelWeight_prime_pow hp le_rfl

lemma fiModelWeight_mul_of_coprime {m n : ℕ} (hcop : Nat.Coprime m n) :
    fiModelWeight (m * n) = fiModelWeight m * fiModelWeight n := by
  by_cases hm : m = 0
  · subst hm; simp [fiModelWeight]
  by_cases hn : n = 0
  · subst hn; simp [fiModelWeight]
  have hmn : m * n ≠ 0 := mul_ne_zero hm hn
  unfold fiModelWeight
  rw [if_neg hmn, if_neg hm, if_neg hn]
  have hpf : (m * n).primeFactors = m.primeFactors ∪ n.primeFactors :=
    Nat.primeFactors_mul hm hn
  have hdisj : Disjoint m.primeFactors n.primeFactors := hcop.disjoint_primeFactors
  have hcard : (m * n).primeFactors.card = m.primeFactors.card + n.primeFactors.card := by
    rw [hpf, Finset.card_union_of_disjoint hdisj]
  by_cases h1 : ∀ q ∈ m.primeFactors, q % 4 = 1
  · by_cases h2 : ∀ q ∈ n.primeFactors, q % 4 = 1
    · have h12 : ∀ q ∈ (m * n).primeFactors, q % 4 = 1 := by
        rw [hpf]; intro q hq
        rcases Finset.mem_union.mp hq with hqm | hqn
        · exact h1 q hqm
        · exact h2 q hqn
      rw [if_pos h12, if_pos h1, if_pos h2, hcard, pow_add]
    · have hnot : ¬ ∀ q ∈ (m * n).primeFactors, q % 4 = 1 := by
        intro hall; apply h2; intro q hq
        exact hall q (hpf ▸ Finset.mem_union_right _ hq)
      rw [if_neg hnot, if_pos h1, if_neg h2, mul_zero]
  · have hnot : ¬ ∀ q ∈ (m * n).primeFactors, q % 4 = 1 := by
      intro hall; apply h1; intro q hq
      exact hall q (hpf ▸ Finset.mem_union_left _ hq)
    rw [if_neg hnot, if_neg h1, zero_mul]

lemma fiModelWeight_eq_rho_of_odd_sqf {d : ℕ} (hodd : Odd d) (hsqf : Squarefree d) :
    fiModelWeight d = rho d := by
  have hd_ne : d ≠ 0 := hsqf.ne_zero
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases hd1 : d = 1
    · subst hd1; rw [fiModelWeight_one, rho_one]
    · have hd2 : 2 ≤ d := by omega
      set p := d.minFac
      have hp : Nat.Prime p := Nat.minFac_prime (by omega)
      have hpd : p ∣ d := Nat.minFac_dvd d
      set m := d / p
      have hdm : d = p * m := (Nat.mul_div_cancel' hpd).symm
      have hm_lt : m < d := Nat.div_lt_self (by omega) hp.one_lt
      have hm_ne : m ≠ 0 := by intro h; rw [h, mul_zero] at hdm; exact hd_ne hdm
      have hp_odd : Odd p := Odd.of_dvd_nat hodd hpd
      have hm_odd : Odd m := Odd.of_dvd_nat hodd ⟨p, by rw [mul_comm]; exact hdm⟩
      have hm_sqf : Squarefree m := hsqf.squarefree_of_dvd ⟨p, by rw [mul_comm]; exact hdm⟩
      have hcop : Nat.Coprime p m := by
        rw [hp.coprime_iff_not_dvd]
        intro hpm
        have hp2 : p * p ∣ d := by
          rcases hpm with ⟨k, hk⟩
          exact ⟨k, by rw [hdm, hk]; ring⟩
        exact hp.not_isUnit (hsqf p hp2)
      have hp_ne2 : p ≠ 2 := by
        intro h2; rw [h2] at hp_odd; rcases hp_odd with ⟨k, hk⟩; omega
      have hrho_p : rho p = if p % 4 = 1 then 2 else 0 := by
        rcases hp.eq_two_or_odd with h2 | hmod2
        · exact absurd h2 hp_ne2
        · have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
          rcases h4 with h1 | h3
          · rw [if_pos h1, rho_prime_eq_two hp h1]
          · rw [if_neg (by omega), rho_prime_eq_zero hp h3]
      rw [hdm, fiModelWeight_mul_of_coprime hcop, rho_mul_of_coprime hcop,
        fiModelWeight_prime hp, hrho_p, ih m hm_lt hm_odd hm_sqf hm_ne]

/-- Non-principal Dirichlet character mod 4 taking values in `ℤ`. -/
def chi4 (n : ℕ) : ℤ :=
  if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

lemma chi4_mul (m n : ℕ) : chi4 (m * n) = chi4 m * chi4 n := by
  unfold chi4
  rw [Nat.mul_mod]
  have hm : m % 4 < 4 := Nat.mod_lt m (by norm_num)
  have hn : n % 4 < 4 := Nat.mod_lt n (by norm_num)
  interval_cases (m % 4) <;> interval_cases (n % 4) <;> norm_num

lemma chi4_pow (n k : ℕ) : chi4 (n ^ k) = (chi4 n) ^ k := by
  induction k with
  | zero => simp [chi4]
  | succ k ih => rw [pow_succ, pow_succ, chi4_mul, ih]

lemma abs_sum_chi4_Icc_le_one (a b : ℕ) :
    |(∑ n ∈ Finset.Icc a b, (chi4 n : ℝ))| ≤ 1 := by
  have hprefix : ∀ N : ℕ, ∑ n ∈ Finset.range N, (chi4 n : ℝ) =
      if N % 4 = 2 ∨ N % 4 = 3 then 1 else 0 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      unfold chi4
      have hN : N % 4 < 4 := Nat.mod_lt N (by norm_num)
      have hN1 : (N + 1) % 4 = (N % 4 + 1) % 4 := by omega
      rw [hN1]
      interval_cases (N % 4) <;> norm_num
  by_cases hab : a ≤ b
  · have hsplit : ∑ n ∈ Finset.Icc a b, (chi4 n : ℝ) =
        (∑ n ∈ Finset.range (b + 1), (chi4 n : ℝ)) - ∑ n ∈ Finset.range a, (chi4 n : ℝ) := by
      have hdisj : Disjoint (Finset.range a) (Finset.Icc a b) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_range, Finset.mem_Icc] at hx1 hx2
        omega
      have hunion : Finset.range a ∪ Finset.Icc a b = Finset.range (b + 1) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]
        omega
      rw [← hunion, Finset.sum_union hdisj]; ring
    rw [hsplit, hprefix (b + 1), hprefix a]
    split_ifs <;> norm_num
  · have hemp : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
    rw [hemp, Finset.sum_empty, abs_zero]
    norm_num

/-- Odd-supported divisor sum `r1Odd n = 1_{Odd n} * sum_{d | n} chi4 d`. -/
def r1Odd (n : ℕ) : ℤ :=
  if Odd n then ∑ d ∈ n.divisors, chi4 d else 0

lemma r1Odd_zero : r1Odd 0 = 0 := by simp [r1Odd]

lemma r1Odd_one : r1Odd 1 = 1 := by simp [r1Odd, chi4]

lemma r1Odd_eq_zero_of_even {n : ℕ} (hn : ¬ Odd n) : r1Odd n = 0 := by
  simp [r1Odd, hn]

lemma r1Odd_mul_of_coprime {m n : ℕ} (hcop : Nat.Coprime m n) :
    r1Odd (m * n) = r1Odd m * r1Odd n := by
  unfold r1Odd
  by_cases hmn : Odd (m * n)
  · have hm : Odd m := (Nat.odd_mul.mp hmn).1
    have hn : Odd n := (Nat.odd_mul.mp hmn).2
    rw [if_pos hmn, if_pos hm, if_pos hn, hcop.divisors_mul, Finset.sum_map, Finset.sum_mul_sum]
    have h1 : ∑ x ∈ (m.divisors ×ˢ n.divisors).attach, chi4 (x.1.1 * x.1.2) =
        ∑ x ∈ m.divisors ×ˢ n.divisors, chi4 (x.1 * x.2) :=
      Finset.sum_attach (m.divisors ×ˢ n.divisors) (fun x => chi4 (x.1 * x.2))
    change ∑ x ∈ (m.divisors ×ˢ n.divisors).attach, chi4 (x.1.1 * x.1.2) = _
    rw [h1, Finset.sum_product]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    exact chi4_mul a b
  · rw [if_neg hmn]
    have hor : ¬ Odd m ∨ ¬ Odd n := by
      by_contra h
      push_neg at h
      exact hmn (h.1.mul h.2)
    rcases hor with hm | hn
    · rw [if_neg hm, zero_mul]
    · rw [if_neg hn, mul_zero]

lemma r1Odd_prime_pow {q : ℕ} (hq : Nat.Prime q) (hq_odd : Odd q) (k : ℕ) :
    r1Odd (q ^ k) = ∑ j ∈ Finset.range (k + 1), (chi4 q) ^ j := by
  unfold r1Odd
  rw [if_pos hq_odd.pow, Nat.divisors_prime_pow hq, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro j _
  exact chi4_pow q j

/-- Helper inner convolution for `fiModelWeight (d * m)`. -/
def fiConvInner (d m : ℕ) : ℤ :=
  ∑ e ∈ d.divisors, (ArithmeticFunction.moebius e : ℤ) *
    ∑ k ∈ m.divisors.filter (fun k => Odd k ∧ Nat.Coprime k d ∧ e * k ^ 2 ∣ m),
      (ArithmeticFunction.moebius k : ℤ) * r1Odd (m / (e * k ^ 2))

private lemma fiConvInner_one (d : ℕ) (hd : 1 ≤ d) : fiConvInner d 1 = 1 := by
  unfold fiConvInner
  have h1 : 1 ∈ d.divisors := Nat.mem_divisors.mpr ⟨one_dvd d, by omega⟩
  rw [Finset.sum_eq_single 1]
  · have hfilt : (Nat.divisors 1).filter (fun k => Odd k ∧ Nat.Coprime k d ∧ 1 * k ^ 2 ∣ 1) = {1} := by
      ext k
      simp only [Nat.divisors_one, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · exact fun h => h.1
      · rintro rfl; exact ⟨rfl, odd_one, Nat.coprime_one_left d, by norm_num⟩
    rw [hfilt, Finset.sum_singleton]
    simp [r1Odd_one]
  · intro e he he1
    have hfilt : (Nat.divisors 1).filter (fun k => Odd k ∧ Nat.Coprime k d ∧ e * k ^ 2 ∣ 1) = ∅ := by
      ext k
      simp only [Nat.divisors_one, Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
        iff_false]
      rintro ⟨rfl, _, _, hdvd⟩
      have : e ∣ 1 := by simpa using hdvd
      exact he1 (Nat.dvd_one.mp this)
    rw [hfilt, Finset.sum_empty, mul_zero]
  · intro h; exact absurd h1 h

private lemma fiConvInner_mul_of_coprime {d m₁ m₂ : ℕ} (hd : 1 ≤ d) (hsqf : Squarefree d)
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (hcop : Nat.Coprime m₁ m₂) :
    fiConvInner d (m₁ * m₂) = fiConvInner d m₁ * fiConvInner d m₂ := by
  classical
  -- Rewrite fiConvInner d m as a sum over pairs (e, k) in d.divisors x m.divisors
  have hrew : ∀ m : ℕ, 1 ≤ m →
      fiConvInner d m =
        ∑ p ∈ (d.divisors ×ˢ m.divisors).filter
            (fun p => Odd p.2 ∧ Nat.Coprime p.2 d ∧ p.1 * p.2 ^ 2 ∣ m),
          (ArithmeticFunction.moebius p.1 : ℤ) * (ArithmeticFunction.moebius p.2 : ℤ) *
            r1Odd (m / (p.1 * p.2 ^ 2)) := by
    intro m _
    unfold fiConvInner
    rw [Finset.sum_filter, Finset.sum_product]
    apply Finset.sum_congr rfl; intro e _
    rw [Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro k _
    split_ifs <;> ring
  rw [hrew (m₁ * m₂) (by nlinarith), hrew m₁ hm₁, hrew m₂ hm₂, Finset.sum_mul_sum,
    ← Finset.sum_product']
  set S₁ := (d.divisors ×ˢ m₁.divisors).filter
      (fun p => Odd p.2 ∧ Nat.Coprime p.2 d ∧ p.1 * p.2 ^ 2 ∣ m₁)
  set S₂ := (d.divisors ×ˢ m₂.divisors).filter
      (fun p => Odd p.2 ∧ Nat.Coprime p.2 d ∧ p.1 * p.2 ^ 2 ∣ m₂)
  set S₁₂ := (d.divisors ×ˢ (m₁ * m₂).divisors).filter
      (fun p => Odd p.2 ∧ Nat.Coprime p.2 d ∧ p.1 * p.2 ^ 2 ∣ m₁ * m₂)
  -- Bijection (p1, p2) in S1 x S2 |-> (p1.1 * p2.1, p1.2 * p2.2) in S12
  symm
  refine Finset.sum_bij (fun (x : (ℕ × ℕ) × (ℕ × ℕ)) _ => (x.1.1 * x.2.1, x.1.2 * x.2.2))
    ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_product, S₁, S₂, S₁₂, Finset.mem_filter, Nat.mem_divisors] at hx ⊢
    rcases hx with ⟨⟨⟨⟨he₁d, _⟩, ⟨hk₁m, _⟩⟩, hodd₁, hcopk₁, hdvd₁⟩,
      ⟨⟨⟨he₂d, _⟩, ⟨hk₂m, _⟩⟩, hodd₂, hcopk₂, hdvd₂⟩⟩
    have he₁m₁ : x.1.1 ∣ m₁ := (dvd_mul_right _ _).trans hdvd₁
    have he₂m₂ : x.2.1 ∣ m₂ := (dvd_mul_right _ _).trans hdvd₂
    have hcop_e : Nat.Coprime x.1.1 x.2.1 := hcop.coprime_dvd_left he₁m₁ |>.coprime_dvd_right he₂m₂
    refine ⟨⟨⟨hcop_e.mul_dvd_of_dvd_of_dvd he₁d he₂d, by omega⟩,
      ⟨mul_dvd_mul hk₁m hk₂m, by nlinarith⟩⟩,
      hodd₁.mul hodd₂, hcopk₁.mul_left hcopk₂, ?_⟩
    have : x.1.1 * x.2.1 * (x.1.2 * x.2.2) ^ 2 = (x.1.1 * x.1.2 ^ 2) * (x.2.1 * x.2.2 ^ 2) := by
      ring
    rw [this]
    exact mul_dvd_mul hdvd₁ hdvd₂
  · intro x hx y hy heq
    simp only [Finset.mem_product, S₁, S₂, Finset.mem_filter, Nat.mem_divisors] at hx hy
    have h1 : x.1.1 * x.2.1 = y.1.1 * y.2.1 := congrArg Prod.fst heq
    have h2 : x.1.2 * x.2.2 = y.1.2 * y.2.2 := congrArg Prod.snd heq
    have hx11 : x.1.1 ∣ m₁ := (dvd_mul_right _ _).trans hx.1.2.2.2
    have hx21 : x.2.1 ∣ m₂ := (dvd_mul_right _ _).trans hx.2.2.2.2
    have hy11 : y.1.1 ∣ m₁ := (dvd_mul_right _ _).trans hy.1.2.2.2
    have hy21 : y.2.1 ∣ m₂ := (dvd_mul_right _ _).trans hy.2.2.2.2
    have he1 : x.1.1 = y.1.1 := by
      apply Nat.dvd_antisymm
      · exact (hcop.coprime_dvd_left hx11 |>.coprime_dvd_right hy21).dvd_of_dvd_mul_right
          ⟨x.2.1, h1.symm⟩
      · exact (hcop.coprime_dvd_left hy11 |>.coprime_dvd_right hx21).dvd_of_dvd_mul_right
          ⟨y.2.1, h1⟩
    have he2 : x.2.1 = y.2.1 := by
      have hx11_pos : 0 < x.1.1 := Nat.pos_of_dvd_of_pos hx11 (by omega)
      rw [he1] at h1; exact Nat.eq_of_mul_eq_mul_left (by omega) h1
    have hk1 : x.1.2 = y.1.2 := by
      apply Nat.dvd_antisymm
      · exact (hcop.coprime_dvd_left hx.1.1.2.1 |>.coprime_dvd_right hy.2.1.2.1).dvd_of_dvd_mul_right
          ⟨x.2.2, h2.symm⟩
      · exact (hcop.coprime_dvd_left hy.1.1.2.1 |>.coprime_dvd_right hx.2.1.2.1).dvd_of_dvd_mul_right
          ⟨y.2.2, h2⟩
    have hk2 : x.2.2 = y.2.2 := by
      have hx12_pos : 0 < x.1.2 := Nat.pos_of_dvd_of_pos hx.1.1.2.1 (by omega)
      rw [hk1] at h2; exact Nat.eq_of_mul_eq_mul_left (by omega) h2
    ext <;> assumption
  · intro p hp
    simp only [S₁₂, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors] at hp
    rcases hp with ⟨⟨⟨he_d, _⟩, ⟨hk_m, _⟩⟩, hodd_k, hcop_k, hdvd⟩
    set e₁ := Nat.gcd p.1 m₁
    set e₂ := Nat.gcd p.1 m₂
    set k₁ := Nat.gcd p.2 m₁
    set k₂ := Nat.gcd p.2 m₂
    have he_m : p.1 ∣ m₁ * m₂ := (dvd_mul_right _ _).trans hdvd
    have he_eq : e₁ * e₂ = p.1 := by
      have h1 : Nat.gcd p.1 (m₁ * m₂) = e₁ * e₂ := hcop.gcd_mul p.1
      rw [Nat.gcd_eq_left he_m] at h1
      exact h1.symm
    have hk_eq : k₁ * k₂ = p.2 := by
      have h1 : Nat.gcd p.2 (m₁ * m₂) = k₁ * k₂ := hcop.gcd_mul p.2
      rw [Nat.gcd_eq_left hk_m] at h1
      exact h1.symm
    have hdvd1 : e₁ * k₁ ^ 2 ∣ m₁ := by
      have hmul_dvd : (e₁ * k₁ ^ 2) * (e₂ * k₂ ^ 2) ∣ m₁ * m₂ := by
        have : (e₁ * k₁ ^ 2) * (e₂ * k₂ ^ 2) = (e₁ * e₂) * (k₁ * k₂) ^ 2 := by ring
        rw [this, he_eq, hk_eq]; exact hdvd
      have hcop12 : Nat.Coprime (e₁ * k₁ ^ 2) m₂ := by
        apply Nat.Coprime.mul_left
        · exact hcop.coprime_dvd_left (Nat.gcd_dvd_right p.1 m₁)
        · exact (hcop.coprime_dvd_left (Nat.gcd_dvd_right p.2 m₁)).pow_left 2
      exact hcop12.dvd_of_dvd_mul_right ((dvd_mul_right _ _).trans hmul_dvd)
    have hdvd2 : e₂ * k₂ ^ 2 ∣ m₂ := by
      have hmul_dvd : (e₁ * k₁ ^ 2) * (e₂ * k₂ ^ 2) ∣ m₁ * m₂ := by
        have : (e₁ * k₁ ^ 2) * (e₂ * k₂ ^ 2) = (e₁ * e₂) * (k₁ * k₂) ^ 2 := by ring
        rw [this, he_eq, hk_eq]; exact hdvd
      have hcop21 : Nat.Coprime (e₂ * k₂ ^ 2) m₁ := by
        apply Nat.Coprime.mul_left
        · exact hcop.symm.coprime_dvd_left (Nat.gcd_dvd_right p.1 m₂)
        · exact (hcop.symm.coprime_dvd_left (Nat.gcd_dvd_right p.2 m₂)).pow_left 2
      exact hcop21.dvd_of_dvd_mul_left ((dvd_mul_left _ _).trans hmul_dvd)
    refine ⟨((e₁, k₁), (e₂, k₂)), ?_, ?_⟩
    · simp only [Finset.mem_product, S₁, S₂, Finset.mem_filter, Nat.mem_divisors]
      have hodd12 := Nat.odd_mul.mp (hk_eq.symm ▸ hodd_k)
      refine ⟨⟨⟨⟨(Nat.gcd_dvd_left p.1 m₁).trans he_d, by omega⟩,
        ⟨Nat.gcd_dvd_right p.2 m₁, by omega⟩⟩,
        hodd12.1, hcop_k.coprime_dvd_left (Nat.gcd_dvd_left p.2 m₁), hdvd1⟩,
        ⟨⟨⟨(Nat.gcd_dvd_left p.1 m₂).trans he_d, by omega⟩,
        ⟨Nat.gcd_dvd_right p.2 m₂, by omega⟩⟩,
        hodd12.2, hcop_k.coprime_dvd_left (Nat.gcd_dvd_left p.2 m₂), hdvd2⟩⟩
    · exact Prod.ext he_eq hk_eq
  · intro x hx
    simp only [Finset.mem_product, S₁, S₂, Finset.mem_filter, Nat.mem_divisors] at hx
    rcases hx with ⟨⟨⟨_, ⟨hk₁m, _⟩⟩, _, _, hdvd₁⟩, ⟨⟨_, ⟨hk₂m, _⟩⟩, _, _, hdvd₂⟩⟩
    have he₁m₁ : x.1.1 ∣ m₁ := (dvd_mul_right _ _).trans hdvd₁
    have he₂m₂ : x.2.1 ∣ m₂ := (dvd_mul_right _ _).trans hdvd₂
    have hcop_e : Nat.Coprime x.1.1 x.2.1 :=
      (hcop.coprime_dvd_left he₁m₁).coprime_dvd_right he₂m₂
    have hcop_k : Nat.Coprime x.1.2 x.2.2 :=
      (hcop.coprime_dvd_left hk₁m).coprime_dvd_right hk₂m
    have hmu_e : ArithmeticFunction.moebius (x.1.1 * x.2.1) =
        ArithmeticFunction.moebius x.1.1 * ArithmeticFunction.moebius x.2.1 :=
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_e
    have hmu_k : ArithmeticFunction.moebius (x.1.2 * x.2.2) =
        ArithmeticFunction.moebius x.1.2 * ArithmeticFunction.moebius x.2.2 :=
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_k
    have hdiv_eq : (m₁ * m₂) / (x.1.1 * x.2.1 * (x.1.2 * x.2.2) ^ 2) =
        (m₁ / (x.1.1 * x.1.2 ^ 2)) * (m₂ / (x.2.1 * x.2.2 ^ 2)) := by
      have hmul : x.1.1 * x.2.1 * (x.1.2 * x.2.2) ^ 2 =
          (x.1.1 * x.1.2 ^ 2) * (x.2.1 * x.2.2 ^ 2) := by ring
      rw [hmul]
      rcases hdvd₁ with ⟨q₁, hq₁⟩
      rcases hdvd₂ with ⟨q₂, hq₂⟩
      have hp1 : 0 < x.1.1 * x.1.2 ^ 2 := Nat.pos_of_dvd_of_pos ⟨q₁, hq₁⟩ (by omega)
      have hp2 : 0 < x.2.1 * x.2.2 ^ 2 := Nat.pos_of_dvd_of_pos ⟨q₂, hq₂⟩ (by omega)
      rw [hq₁, hq₂, Nat.mul_div_right q₁ hp1, Nat.mul_div_right q₂ hp2]
      have hre : x.1.1 * x.1.2 ^ 2 * q₁ * (x.2.1 * x.2.2 ^ 2 * q₂) =
          x.1.1 * x.1.2 ^ 2 * (x.2.1 * x.2.2 ^ 2) * (q₁ * q₂) := by ring
      rw [hre, Nat.mul_div_right (q₁ * q₂) (Nat.mul_pos hp1 hp2)]
    have hcop_q : Nat.Coprime (m₁ / (x.1.1 * x.1.2 ^ 2)) (m₂ / (x.2.1 * x.2.2 ^ 2)) :=
      (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hdvd₁)).coprime_dvd_right
        (Nat.div_dvd_of_dvd hdvd₂)
    rw [hmu_e, hmu_k, hdiv_eq, r1Odd_mul_of_coprime hcop_q]
    ring

/-- Exact convolution identity for `fiModelWeight (d * m)` on odd squarefree `d` and `m >= 1`. -/
theorem fiModelWeight_mul_sqf_eq_sum {d m : ℕ} (hodd : Odd d) (hsqf : Squarefree d) (hm : 1 ≤ m) :
    (fiModelWeight (d * m) : ℤ) = (rho d : ℤ) * fiConvInner d m := by
  have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero hsqf.ne_zero
  -- Check prime-power multiplicativity by strong induction on m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm1 : m = 1
    · subst hm1
      rw [mul_one, fiModelWeight_eq_rho_of_odd_sqf hodd hsqf, fiConvInner_one d hd_pos, mul_one]
    · have hm2 : 2 ≤ m := by omega
      set p := m.minFac
      have hp : Nat.Prime p := Nat.minFac_prime (by omega)
      set a := m.factorization p
      have ha_pos : 1 ≤ a := by
        have hdvd : p ∣ m := Nat.minFac_dvd m
        exact Nat.Prime.factorization_pos_of_dvd hp (by omega) hdvd
      set m' := m / p ^ a
      have hpa_dvd : p ^ a ∣ m := Nat.ordProj_dvd m p
      have hm_eq : m = p ^ a * m' := (Nat.mul_div_cancel' hpa_dvd).symm
      have hcop_pm' : Nat.Coprime (p ^ a) m' := by
        apply Nat.Coprime.pow_left
        rw [hp.coprime_iff_not_dvd]
        intro hpm'
        have hpa1 : p ^ (a + 1) ∣ m := by
          rcases hpm' with ⟨t, ht⟩
          exact ⟨t, by rw [hm_eq, ht, pow_succ]; ring⟩
        have hle := (hp.pow_dvd_iff_le_factorization (by omega)).mp hpa1
        omega
      have hm'_pos : 1 ≤ m' := Nat.div_pos (Nat.le_of_dvd (by omega) hpa_dvd) (pow_pos hp.pos a)
      -- First prove the prime-power case m = p^a
      have hpp : (fiModelWeight (d * p ^ a) : ℤ) = (rho d : ℤ) * fiConvInner d (p ^ a) := by
        by_cases hp2 : p = 2
        · rw [hp2]
          have hev_dm : 2 ∣ d * 2 ^ a := dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) d
          rw [fiModelWeight_eq_zero_of_even hev_dm]
          have hconv0 : fiConvInner d (2 ^ a) = 0 := by
            unfold fiConvInner
            apply Finset.sum_eq_zero; intro e he
            apply mul_eq_zero_of_right
            apply Finset.sum_eq_zero; intro k hk
            simp only [Finset.mem_filter, Nat.mem_divisors] at he hk
            have he_odd : Odd e := Odd.of_dvd_nat hodd he.1
            have hk_odd : Odd k := hk.2.1
            have hek_odd : Odd (e * k ^ 2) := he_odd.mul hk_odd.pow
            have hdvd_ek : e * k ^ 2 ∣ 2 ^ a := hk.2.2.2
            have hek1 : e * k ^ 2 = 1 := by
              have hcop2 : Nat.Coprime (e * k ^ 2) (2 ^ a) :=
                (Nat.coprime_two_right.mpr hek_odd).pow_right a
              exact Nat.dvd_one.mp (hcop2.dvd_of_dvd_mul_right (by simpa using hdvd_ek))
            rw [hek1, Nat.div_one]
            have hnot_odd : ¬ Odd (2 ^ a) := by
              intro h
              have : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
              rcases h with ⟨t, ht⟩; rcases this with ⟨s, hs⟩; omega
            rw [r1Odd_eq_zero_of_even hnot_odd, mul_zero]
          rw [hconv0, mul_zero]; simp
        · have hp_odd : Odd p := hp.odd_of_ne_two hp2
          by_cases hpd : p ∣ d
          · -- Case p | d: k must be 1, e in {1, p}
            have hconv_eq : fiConvInner d (p ^ a) = r1Odd (p ^ a) - r1Odd (p ^ (a - 1)) := by
              unfold fiConvInner
              have hinner : ∀ e ∈ d.divisors,
                  (ArithmeticFunction.moebius e : ℤ) *
                    ∑ k ∈ (p ^ a).divisors.filter
                        (fun k => Odd k ∧ Nat.Coprime k d ∧ e * k ^ 2 ∣ p ^ a),
                      (ArithmeticFunction.moebius k : ℤ) * r1Odd (p ^ a / (e * k ^ 2)) =
                    if e = 1 then r1Odd (p ^ a)
                    else if e = p then -r1Odd (p ^ (a - 1))
                    else 0 := by
                intro e he
                have hk_only1 : ∀ k ∈ (p ^ a).divisors.filter
                    (fun k => Odd k ∧ Nat.Coprime k d ∧ e * k ^ 2 ∣ p ^ a), k = 1 := by
                  intro k hk
                  simp only [Finset.mem_filter, Nat.mem_divisors] at hk
                  rcases (Nat.dvd_prime_pow hp).mp hk.1.1 with ⟨j, _, rfl⟩
                  by_cases hj : j = 0
                  · simp [hj]
                  · exfalso
                    have hpk : p ∣ p ^ j := dvd_pow_self p hj
                    have hp_gcd : p ∣ Nat.gcd (p ^ j) d := Nat.dvd_gcd hpk hpd
                    rw [hk.2.2.1.gcd_eq_one] at hp_gcd
                    exact hp.ne_one (Nat.dvd_one.mp hp_gcd)
                by_cases he1 : e = 1
                · subst he1
                  rw [if_pos rfl]
                  have hfilt : (p ^ a).divisors.filter
                      (fun k => Odd k ∧ Nat.Coprime k d ∧ 1 * k ^ 2 ∣ p ^ a) = {1} := by
                    ext k
                    simp only [Finset.mem_singleton]
                    constructor
                    · exact hk_only1 k
                    · rintro rfl
                      simp only [Finset.mem_filter, Nat.mem_divisors]
                      exact ⟨⟨one_dvd _, pow_ne_zero a hp.ne_zero⟩, odd_one,
                        Nat.coprime_one_left d, by simp⟩
                  rw [hfilt, Finset.sum_singleton]; simp
                · by_cases hep : e = p
                  · subst hep
                    rw [if_neg hp.ne_one, if_pos rfl]
                    have hfilt : (p ^ a).divisors.filter
                        (fun k => Odd k ∧ Nat.Coprime k d ∧ p * k ^ 2 ∣ p ^ a) = {1} := by
                      ext k
                      simp only [Finset.mem_singleton]
                      constructor
                      · exact hk_only1 k
                      · rintro rfl
                        simp only [Finset.mem_filter, Nat.mem_divisors]
                        refine ⟨⟨one_dvd _, pow_ne_zero a hp.ne_zero⟩, odd_one,
                          Nat.coprime_one_left d, ?_⟩
                        rw [one_pow, mul_one]
                        exact dvd_pow_self p (by omega)
                    rw [hfilt, Finset.sum_singleton, ArithmeticFunction.moebius_apply_prime hp]
                    have hdiv : p ^ a / (p * 1 ^ 2) = p ^ (a - 1) := by
                      rw [one_pow, mul_one]
                      obtain ⟨b, hb⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
                      rw [hb, pow_succ', Nat.mul_div_right _ hp.pos, Nat.add_sub_cancel]
                    rw [hdiv]; simp
                  · rw [if_neg he1, if_neg hep]
                    have hfilt : (p ^ a).divisors.filter
                        (fun k => Odd k ∧ Nat.Coprime k d ∧ e * k ^ 2 ∣ p ^ a) = ∅ := by
                      ext k
                      simp only [Finset.notMem_empty, iff_false]
                      intro hk
                      have hk1 := hk_only1 k hk
                      subst hk1
                      simp only [Finset.mem_filter, Nat.mem_divisors] at he hk
                      have hed : e ∣ p ^ a := by simpa using hk.2.2.2
                      rcases (Nat.dvd_prime_pow hp).mp hed with ⟨j, _, rfl⟩
                      have hj2 : 2 ≤ j := by
                        by_contra hlt
                        interval_cases j
                        · exact he1 (by simp)
                        · exact hep (by simp)
                      have hp2_dvd : p * p ∣ d := by
                        have h1 : p ^ 2 ∣ p ^ j := Nat.pow_dvd_pow p hj2
                        rw [sq] at h1
                        exact h1.trans he.1
                      exact hp.not_isUnit (hsqf p hp2_dvd)
                    rw [hfilt, Finset.sum_empty, mul_zero]
              rw [Finset.sum_congr rfl hinner]
              have h1mem : 1 ∈ d.divisors := Nat.mem_divisors.mpr ⟨one_dvd d, by omega⟩
              have hpmem : p ∈ d.divisors := Nat.mem_divisors.mpr ⟨hpd, by omega⟩
              have hsum_two : ∑ e ∈ d.divisors,
                    (if e = 1 then r1Odd (p ^ a) else if e = p then -r1Odd (p ^ (a - 1)) else 0) =
                  r1Odd (p ^ a) - r1Odd (p ^ (a - 1)) := by
                have hsub : ({1, p} : Finset ℕ) ⊆ d.divisors := by
                  intro x hx
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl
                  · exact h1mem
                  · exact hpmem
                rw [← Finset.sum_subset hsub]
                · rw [Finset.sum_pair hp.ne_one.symm]
                  simp [hp.ne_one]
                  ring
                · intro x _ hx
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
                  rw [if_neg hx.1, if_neg hx.2]
              exact hsum_two
            -- Evaluate both sides by p % 4
            have h4 : p % 4 = 1 ∨ p % 4 = 3 := by
              rcases hp_odd with ⟨t, ht⟩; omega
            rcases h4 with hp1 | hp3
            · have hchi : chi4 p = 1 := by unfold chi4; rw [if_pos hp1]
              have hr_diff : r1Odd (p ^ a) - r1Odd (p ^ (a - 1)) = 1 := by
                rw [r1Odd_prime_pow hp hp_odd a, r1Odd_prime_pow hp hp_odd (a - 1), hchi]
                have h1 : ∀ k : ℕ, ∑ _j ∈ Finset.range (k + 1), (1 : ℤ) ^ _j = (k + 1 : ℤ) := by
                  intro k; simp
                simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
                omega
              have hpf_eq : (d * p ^ a).primeFactors = d.primeFactors := by
                rw [Nat.primeFactors_mul (by omega) (pow_ne_zero a hp.ne_zero),
                  Nat.primeFactors_pow p (by omega), hp.primeFactors]
                ext q; simp only [Finset.mem_union, Finset.mem_singleton]
                constructor
                · rintro (hq | rfl)
                  · exact hq
                  · exact Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩
                · exact Or.inl
              have hmw_eq : fiModelWeight (d * p ^ a) = fiModelWeight d := by
                unfold fiModelWeight
                have hd_ne : d ≠ 0 := by omega
                have hdp_ne : d * p ^ a ≠ 0 := mul_ne_zero hd_ne (pow_ne_zero a hp.ne_zero)
                rw [if_neg hdp_ne, if_neg hd_ne, hpf_eq]
              rw [hconv_eq, hr_diff, mul_one, hmw_eq, fiModelWeight_eq_rho_of_odd_sqf hodd hsqf]
            · -- p % 4 = 3 and p | d => both rho d and fiModelWeight (d * p^a) are 0
              have hrho0 : rho d = 0 := by
                rcases hpd with ⟨t, rfl⟩
                have hcop_pt : Nat.Coprime p t := by
                  rw [hp.coprime_iff_not_dvd]
                  intro hpt
                  exact hp.not_isUnit (hsqf p (mul_dvd_mul_left p hpt))
                rw [rho_mul_of_coprime hcop_pt, rho_prime_eq_zero hp hp3, zero_mul]
              have hmw0 : fiModelWeight (d * p ^ a) = 0 := by
                unfold fiModelWeight
                rw [if_neg (mul_ne_zero (by omega) (pow_ne_zero a hp.ne_zero))]
                have hnot : ¬ ∀ q ∈ (d * p ^ a).primeFactors, q % 4 = 1 := by
                  intro hall
                  have hmem : p ∈ (d * p ^ a).primeFactors :=
                    Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_of_dvd_left hpd _,
                      mul_ne_zero (by omega) (pow_ne_zero a hp.ne_zero)⟩
                  have := hall p hmem; omega
                rw [if_neg hnot]
              rw [hrho0, hmw0]; simp
          · -- Case p ∤ d: e must be 1, k in {1, p} (if a >= 2) or {1} (if a = 1)
            have hcop_dp : Nat.Coprime d (p ^ a) :=
              (hp.coprime_iff_not_dvd.mpr hpd).symm.pow_right a
            rw [fiModelWeight_mul_of_coprime hcop_dp, fiModelWeight_eq_rho_of_odd_sqf hodd hsqf,
              fiModelWeight_prime_pow hp ha_pos, Nat.cast_mul]
            congr 1
            -- Show fiConvInner d (p^a) = if p % 4 = 1 then 2 else 0
            have hconv_eq : fiConvInner d (p ^ a) =
                if 2 ≤ a then r1Odd (p ^ a) - r1Odd (p ^ (a - 2)) else r1Odd (p ^ a) := by
              unfold fiConvInner
              have h1mem : 1 ∈ d.divisors := Nat.mem_divisors.mpr ⟨one_dvd d, by omega⟩
              rw [Finset.sum_eq_single 1]
              · simp only [ArithmeticFunction.moebius_apply_one, one_mul]
                by_cases ha2 : 2 ≤ a
                · rw [if_pos ha2]
                  set S := (p ^ a).divisors.filter
                      (fun k => Odd k ∧ Nat.Coprime k d ∧ k ^ 2 ∣ p ^ a)
                  have hsub : ({1, p} : Finset ℕ) ⊆ S := by
                    intro k hk
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
                    simp only [S, Finset.mem_filter, Nat.mem_divisors]
                    rcases hk with rfl | rfl
                    · exact ⟨⟨one_dvd _, pow_ne_zero a hp.ne_zero⟩, odd_one,
                        Nat.coprime_one_left d, by simp⟩
                    · exact ⟨⟨dvd_pow_self p (by omega), pow_ne_zero a hp.ne_zero⟩, hp_odd,
                        hp.coprime_iff_not_dvd.mpr hpd, Nat.pow_dvd_pow p ha2⟩
                  rw [← Finset.sum_subset hsub]
                  · rw [Finset.sum_pair hp.ne_one.symm, ArithmeticFunction.moebius_apply_one,
                      ArithmeticFunction.moebius_apply_prime hp]
                    have hdiv2 : p ^ a / p ^ 2 = p ^ (a - 2) := by
                      obtain ⟨b, hb⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
                      rw [hb, pow_add, Nat.mul_div_cancel _ (pow_pos hp.pos 2), Nat.add_sub_cancel]
                    simp [hdiv2]; ring
                  · intro k hk hnot
                    simp only [S, Finset.mem_filter, Nat.mem_divisors] at hk
                    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
                    rcases (Nat.dvd_prime_pow hp).mp hk.1.1 with ⟨j, _, rfl⟩
                    have hj2 : 2 ≤ j := by
                      by_contra hlt
                      interval_cases j
                      · exact hnot.1 (by simp)
                      · exact hnot.2 (by simp)
                    have hnsqf : ¬ Squarefree (p ^ j) := by
                      intro hsq
                      exact hp.not_isUnit (hsq p (by rw [← sq]; exact Nat.pow_dvd_pow p hj2))
                    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsqf, zero_mul]
                · rw [if_neg ha2]
                  have ha1 : a = 1 := by omega
                  rw [ha1]
                  have hfilt : (p ^ 1).divisors.filter
                      (fun k => Odd k ∧ Nat.Coprime k d ∧ k ^ 2 ∣ p ^ 1) = {1} := by
                    ext k
                    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
                    constructor
                    · rintro ⟨⟨hk, _⟩, _, _, hk2⟩
                      rcases (Nat.dvd_prime_pow hp).mp hk with ⟨j, hj, rfl⟩
                      interval_cases j
                      · rfl
                      · exfalso
                        have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos (by simpa using hk2)
                        have := hp.two_le; nlinarith
                    · rintro rfl
                      exact ⟨⟨one_dvd _, by simp [hp.ne_zero]⟩, odd_one, Nat.coprime_one_left d, by simp⟩
                  rw [hfilt, Finset.sum_singleton]; simp
              · intro e he he1
                have hfilt : (p ^ a).divisors.filter
                    (fun k => Odd k ∧ Nat.Coprime k d ∧ e * k ^ 2 ∣ p ^ a) = ∅ := by
                  ext k
                  simp only [Finset.mem_filter, Nat.mem_divisors, Finset.notMem_empty, iff_false]
                  rintro ⟨_, _, _, hed⟩
                  have he_pa : e ∣ p ^ a := (dvd_mul_right _ _).trans hed
                  have he_d : e ∣ d := (Nat.mem_divisors.mp he).1
                  have he_gcd : e ∣ Nat.gcd d (p ^ a) := Nat.dvd_gcd he_d he_pa
                  rw [hcop_dp.gcd_eq_one] at he_gcd
                  exact he1 (Nat.dvd_one.mp he_gcd)
                rw [hfilt, Finset.sum_empty, mul_zero]
              · intro h; exact absurd h1mem h
            rw [hconv_eq]
            have h4 : p % 4 = 1 ∨ p % 4 = 3 := by rcases hp_odd with ⟨t, ht⟩; omega
            rcases h4 with hp1 | hp3
            · rw [if_pos hp1]
              have hchi : chi4 p = 1 := by unfold chi4; rw [if_pos hp1]
              by_cases ha2 : 2 ≤ a
              · rw [if_pos ha2, r1Odd_prime_pow hp hp_odd a, r1Odd_prime_pow hp hp_odd (a - 2), hchi]
                simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
                omega
              · have ha1 : a = 1 := by omega
                rw [ha1, if_neg (by omega), r1Odd_prime_pow hp hp_odd 1, hchi]
                simp
            · rw [if_neg (by omega)]
              have hchi : chi4 p = -1 := by unfold chi4; rw [if_neg (by omega), if_pos hp3]
              have halt : ∀ k : ℕ, ∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ j =
                  if Even k then 1 else 0 := by
                intro k
                induction k with
                | zero => simp
                | succ k ihk =>
                  rw [Finset.sum_range_succ, ihk]
                  by_cases hk : Even k
                  · rw [if_pos hk, if_neg (by rcases hk with ⟨t, rfl⟩; intro ⟨s, hs⟩; omega)]
                    rcases hk with ⟨t, rfl⟩
                    have : (-1 : ℤ) ^ (t + t + 1) = -1 := by
                      have : t + t + 1 = 2 * t + 1 := by omega
                      rw [this, pow_succ, pow_mul]; norm_num
                    linarith
                  · rw [if_neg hk]
                    have hodd_k : Odd k := Nat.not_even_iff_odd.mp hk
                    have hev1 : Even (k + 1) := hodd_k.add_one
                    rw [if_pos hev1]
                    rcases hev1 with ⟨t, ht⟩
                    have : (-1 : ℤ) ^ (k + 1) = 1 := by
                      have : k + 1 = 2 * t := by omega
                      rw [this, pow_mul]; norm_num
                    linarith
              by_cases ha2 : 2 ≤ a
              · rw [if_pos ha2, r1Odd_prime_pow hp hp_odd a, r1Odd_prime_pow hp hp_odd (a - 2),
                  hchi, halt a, halt (a - 2)]
                have hev_iff : Even (a - 2) ↔ Even a := by
                  obtain ⟨b, hb⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
                  rw [hb]; simp [Nat.even_add]
                split_ifs with h1 h2 h2
                · ring
                · exact absurd (hev_iff.mpr h1) h2
                · exact absurd (hev_iff.mp h2) h1
                · ring
              · have ha1 : a = 1 := by omega
                rw [ha1, if_neg (by omega), r1Odd_prime_pow hp hp_odd 1, hchi, halt 1]
                simp
      -- Now combine p^a and m'
      by_cases hm'1 : m' = 1
      · rw [hm_eq, hm'1, mul_one]; exact hpp
      · have hm'_lt : m' < m := by
          have hp2 : 2 ≤ p ^ a := by
            have := hp.two_le
            calc 2 ≤ p := this
              _ = p ^ 1 := (pow_one p).symm
              _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha_pos
          nlinarith
        have hih := ih m' hm'_lt hm'_pos
        rw [hm_eq, fiConvInner_mul_of_coprime hd_pos hsqf (pow_pos hp.pos a) hm'_pos hcop_pm']
        -- Also express fiModelWeight (d * (p^a * m'))
        by_cases hrho0 : rho d = 0
        · have hnot : ¬ ∀ q ∈ d.primeFactors, q % 4 = 1 := by
            intro hall
            have hmw_pos : 0 < fiModelWeight d := by
              unfold fiModelWeight
              rw [if_neg (by omega), if_pos hall]
              exact pow_pos (by norm_num) _
            rw [fiModelWeight_eq_rho_of_odd_sqf hodd hsqf, hrho0] at hmw_pos
            omega
          have hmw0 : fiModelWeight (d * (p ^ a * m')) = 0 := by
            unfold fiModelWeight
            rw [if_neg (mul_ne_zero (by omega) (mul_ne_zero (pow_ne_zero a hp.ne_zero) (by omega)))]
            have hnot2 : ¬ ∀ q ∈ (d * (p ^ a * m')).primeFactors, q % 4 = 1 := by
              intro hall; apply hnot; intro q hq
              apply hall q
              rw [Nat.primeFactors_mul (by omega) (mul_ne_zero (pow_ne_zero a hp.ne_zero) (by omega))]
              exact Finset.mem_union_left _ hq
            rw [if_neg hnot2]
          rw [hrho0, hmw0]; simp
        · -- rho d != 0, so we can compare via prime factors of d * p^a * m'
          have hcop_d_split : ∀ (u v : ℕ), 1 ≤ u → 1 ≤ v → Nat.Coprime u v →
              (fiModelWeight d : ℤ) * (fiModelWeight (d * (u * v)) : ℤ) =
                (fiModelWeight (d * u) : ℤ) * (fiModelWeight (d * v) : ℤ) := by
            intro u v hu hv huv
            have hpf_u : (d * u).primeFactors = d.primeFactors ∪ u.primeFactors :=
              Nat.primeFactors_mul (by omega) (by omega)
            have hpf_v : (d * v).primeFactors = d.primeFactors ∪ v.primeFactors :=
              Nat.primeFactors_mul (by omega) (by omega)
            have hpf_uv : (d * (u * v)).primeFactors =
                d.primeFactors ∪ (u.primeFactors ∪ v.primeFactors) := by
              rw [Nat.primeFactors_mul (by omega) (mul_ne_zero (by omega) (by omega)),
                Nat.primeFactors_mul (by omega) (by omega)]
            have hdisj_uv : Disjoint u.primeFactors v.primeFactors := huv.disjoint_primeFactors
            have hall_d : ∀ q ∈ d.primeFactors, q % 4 = 1 := by
              by_contra hnot
              have hmw0 : fiModelWeight d = 0 := by
                unfold fiModelWeight; rw [if_neg (by omega), if_neg hnot]
              rw [fiModelWeight_eq_rho_of_odd_sqf hodd hsqf] at hmw0
              exact hrho0 hmw0
            by_cases hall_u : ∀ q ∈ u.primeFactors, q % 4 = 1
            · by_cases hall_v : ∀ q ∈ v.primeFactors, q % 4 = 1
              · have hcard : (d.primeFactors.card + (d * (u * v)).primeFactors.card) =
                    (d * u).primeFactors.card + (d * v).primeFactors.card := by
                  rw [hpf_u, hpf_v, hpf_uv]
                  have h1 : (d.primeFactors ∪ u.primeFactors).card =
                      d.primeFactors.card + (u.primeFactors \ d.primeFactors).card := by
                    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
                      Finset.union_sdiff_self_eq_union]
                  have h2 : (d.primeFactors ∪ v.primeFactors).card =
                      d.primeFactors.card + (v.primeFactors \ d.primeFactors).card := by
                    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
                      Finset.union_sdiff_self_eq_union]
                  have h3 : (d.primeFactors ∪ (u.primeFactors ∪ v.primeFactors)).card =
                      d.primeFactors.card +
                        ((u.primeFactors \ d.primeFactors) ∪ (v.primeFactors \ d.primeFactors)).card := by
                    have heq : d.primeFactors ∪ (u.primeFactors ∪ v.primeFactors) =
                        d.primeFactors ∪ ((u.primeFactors \ d.primeFactors) ∪
                          (v.primeFactors \ d.primeFactors)) := by
                      ext q; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
                    rw [heq, Finset.card_union_of_disjoint]
                    rw [Finset.disjoint_union_right]
                    exact ⟨Finset.disjoint_sdiff, Finset.disjoint_sdiff⟩
                  have hdisj_sdiff :
                      Disjoint (u.primeFactors \ d.primeFactors) (v.primeFactors \ d.primeFactors) :=
                    hdisj_uv.mono Finset.sdiff_subset Finset.sdiff_subset
                  rw [h1, h2, h3, Finset.card_union_of_disjoint hdisj_sdiff]; omega
                have hmw_val : ∀ k : ℕ, 1 ≤ k → (∀ q ∈ k.primeFactors, q % 4 = 1) →
                    fiModelWeight k = 2 ^ k.primeFactors.card := by
                  intro k hk hall; unfold fiModelWeight; rw [if_neg (by omega), if_pos hall]
                have hdu : ∀ q ∈ (d * u).primeFactors, q % 4 = 1 := by
                  rw [hpf_u]; intro q hq; rcases Finset.mem_union.mp hq with h | h
                  · exact hall_d q h
                  · exact hall_u q h
                have hdv : ∀ q ∈ (d * v).primeFactors, q % 4 = 1 := by
                  rw [hpf_v]; intro q hq; rcases Finset.mem_union.mp hq with h | h
                  · exact hall_d q h
                  · exact hall_v q h
                have hduv : ∀ q ∈ (d * (u * v)).primeFactors, q % 4 = 1 := by
                  rw [hpf_uv]; intro q hq; rcases Finset.mem_union.mp hq with h | h
                  · exact hall_d q h
                  · rcases Finset.mem_union.mp h with h | h
                    · exact hall_u q h
                    · exact hall_v q h
                have hduv_pos : 1 ≤ d * (u * v) := Nat.mul_pos hd_pos (Nat.mul_pos hu hv)
                have hdu_pos : 1 ≤ d * u := Nat.mul_pos hd_pos hu
                have hdv_pos : 1 ≤ d * v := Nat.mul_pos hd_pos hv
                rw [hmw_val d hd_pos hall_d, hmw_val (d * (u * v)) hduv_pos hduv,
                  hmw_val (d * u) hdu_pos hdu, hmw_val (d * v) hdv_pos hdv]
                exact_mod_cast (by rw [← pow_add, ← pow_add, hcard] :
                  2 ^ d.primeFactors.card * 2 ^ (d * (u * v)).primeFactors.card =
                    2 ^ (d * u).primeFactors.card * 2 ^ (d * v).primeFactors.card)
              · have h1 : fiModelWeight (d * v) = 0 := by
                  unfold fiModelWeight; rw [if_neg (mul_ne_zero (by omega) (by omega))]
                  rw [if_neg (fun h => hall_v (fun q hq => h q (hpf_v ▸ Finset.mem_union_right _ hq)))]
                have h2 : fiModelWeight (d * (u * v)) = 0 := by
                  unfold fiModelWeight
                  rw [if_neg (mul_ne_zero (by omega) (mul_ne_zero (by omega) (by omega)))]
                  rw [if_neg (fun h => hall_v (fun q hq =>
                    h q (hpf_uv ▸ Finset.mem_union_right _ (Finset.mem_union_right _ hq))))]
                rw [h1, h2]; simp
            · have h1 : fiModelWeight (d * u) = 0 := by
                unfold fiModelWeight; rw [if_neg (mul_ne_zero (by omega) (by omega))]
                rw [if_neg (fun h => hall_u (fun q hq => h q (hpf_u ▸ Finset.mem_union_right _ hq)))]
              have h2 : fiModelWeight (d * (u * v)) = 0 := by
                unfold fiModelWeight
                rw [if_neg (mul_ne_zero (by omega) (mul_ne_zero (by omega) (by omega)))]
                rw [if_neg (fun h => hall_u (fun q hq =>
                  h q (hpf_uv ▸ Finset.mem_union_right _ (Finset.mem_union_left _ hq))))]
              rw [h1, h2]; simp
          have hmul := hcop_d_split (p ^ a) m' (pow_pos hp.pos a) hm'_pos hcop_pm'
          rw [fiModelWeight_eq_rho_of_odd_sqf hodd hsqf, hpp, hih] at hmul
          have hrho_ne : (rho d : ℤ) ≠ 0 := by exact_mod_cast hrho0
          have hmul' : (rho d : ℤ) * (fiModelWeight (d * (p ^ a * m')) : ℤ) =
              (rho d : ℤ) * ((rho d : ℤ) * (fiConvInner d (p ^ a) * fiConvInner d m')) := by
            linarith
          exact mul_left_cancel₀ hrho_ne hmul'

/-! ### Leibniz series and Dirichlet hyperbola bound for `r1Odd` -/

private noncomputable def leibnizPartial (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)

private lemma leibniz_even_mono : Monotone (fun m : ℕ => leibnizPartial (2 * m)) := by
  apply monotone_nat_of_le_succ
  intro m
  unfold leibnizPartial
  have h1 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
  rw [h1, Finset.sum_range_succ, Finset.sum_range_succ]
  have hev : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
  have hodd : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_succ, hev]; norm_num
  rw [hev, hodd]
  have hpos1 : (0 : ℝ) < 2 * ((2 * m : ℕ) : ℝ) + 1 := by positivity
  have hle : 2 * ((2 * m : ℕ) : ℝ) + 1 ≤ 2 * ((2 * m + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
  have hdiv : (1 : ℝ) / (2 * ((2 * m + 1 : ℕ) : ℝ) + 1) ≤
      (1 : ℝ) / (2 * ((2 * m : ℕ) : ℝ) + 1) := one_div_le_one_div_of_le hpos1 hle
  have hneg : (-1 : ℝ) / (2 * ((2 * m + 1 : ℕ) : ℝ) + 1) =
      -((1 : ℝ) / (2 * ((2 * m + 1 : ℕ) : ℝ) + 1)) := by ring
  rw [hneg]; linarith

private lemma leibniz_odd_anti : Antitone (fun m : ℕ => leibnizPartial (2 * m + 1)) := by
  apply antitone_nat_of_succ_le
  intro m
  unfold leibnizPartial
  have h1 : 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 := by omega
  rw [h1, Finset.sum_range_succ, Finset.sum_range_succ]
  have hodd : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  have hev : (-1 : ℝ) ^ (2 * m + 1 + 1) = 1 := by rw [pow_succ, hodd]; norm_num
  rw [hodd, hev]
  have hpos1 : (0 : ℝ) < 2 * ((2 * m + 1 : ℕ) : ℝ) + 1 := by positivity
  have hle : 2 * ((2 * m + 1 : ℕ) : ℝ) + 1 ≤ 2 * ((2 * m + 1 + 1 : ℕ) : ℝ) + 1 := by
    push_cast; linarith
  have hdiv : (1 : ℝ) / (2 * ((2 * m + 1 + 1 : ℕ) : ℝ) + 1) ≤
      (1 : ℝ) / (2 * ((2 * m + 1 : ℕ) : ℝ) + 1) := one_div_le_one_div_of_le hpos1 hle
  have hneg : (-1 : ℝ) / (2 * ((2 * m + 1 : ℕ) : ℝ) + 1) =
      -((1 : ℝ) / (2 * ((2 * m + 1 : ℕ) : ℝ) + 1)) := by ring
  rw [hneg]; linarith

lemma abs_leibnizPartial_sub_pi_div_four_le (N : ℕ) :
    |leibnizPartial N - Real.pi / 4| ≤ 1 / (2 * (N : ℝ) + 1) := by
  have htend : Filter.Tendsto leibnizPartial Filter.atTop (nhds (Real.pi / 4)) :=
    Real.tendsto_sum_pi_div_four
  have heven_le : ∀ m : ℕ, leibnizPartial (2 * m) ≤ Real.pi / 4 := by
    intro m
    have hsub : Filter.Tendsto (fun k => leibnizPartial (2 * k)) Filter.atTop (nhds (Real.pi / 4)) :=
      htend.comp (Filter.tendsto_atTop_mono (fun k => by omega : ∀ k, k ≤ 2 * k) Filter.tendsto_id)
    exact ge_of_tendsto hsub (Filter.eventually_atTop.mpr ⟨m, fun k hk => leibniz_even_mono hk⟩)
  have hodd_ge : ∀ m : ℕ, Real.pi / 4 ≤ leibnizPartial (2 * m + 1) := by
    intro m
    have hsub : Filter.Tendsto (fun k => leibnizPartial (2 * k + 1)) Filter.atTop (nhds (Real.pi / 4)) :=
      htend.comp (Filter.tendsto_atTop_mono (fun k => by omega : ∀ k, k ≤ 2 * k + 1) Filter.tendsto_id)
    exact le_of_tendsto hsub (Filter.eventually_atTop.mpr ⟨m, fun k hk => leibniz_odd_anti hk⟩)
  rcases Nat.even_or_odd N with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h2m : m + m = 2 * m := by omega
    rw [h2m]
    have h1 := heven_le m
    have h2 := hodd_ge m
    have hstep : leibnizPartial (2 * m + 1) = leibnizPartial (2 * m) + 1 / (2 * ((2 * m : ℕ) : ℝ) + 1) := by
      unfold leibnizPartial
      rw [Finset.sum_range_succ]
      have : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
      rw [this]
    rw [abs_le]; constructor <;> linarith
  · have h1 := hodd_ge m
    have h2 := heven_le (m + 1)
    have hstep : leibnizPartial (2 * (m + 1)) =
        leibnizPartial (2 * m + 1) - 1 / (2 * ((2 * m + 1 : ℕ) : ℝ) + 1) := by
      unfold leibnizPartial
      have h2m2 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
      rw [h2m2, Finset.sum_range_succ]
      have : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      rw [this]; ring
    rw [abs_le]; constructor <;> linarith

/-- Partial sum of `chi4 d / d` up to `N` approximates `pi / 4` within `1 / (N + 1)`. -/
theorem abs_sum_chi4_div_sub_pi_div_four_le (N : ℕ) (hN : 1 ≤ N) :
    |∑ d ∈ Finset.Icc 1 N, (chi4 d : ℝ) / (d : ℝ) - Real.pi / 4| ≤ 1 / (N : ℝ) := by
  set K := (N + 1) / 2
  have hsum_eq : ∑ d ∈ Finset.Icc 1 N, (chi4 d : ℝ) / (d : ℝ) = leibnizPartial K := by
    unfold leibnizPartial
    have hfilt : ∑ d ∈ Finset.Icc 1 N, (chi4 d : ℝ) / (d : ℝ) =
        ∑ d ∈ (Finset.Icc 1 N).filter Odd, (chi4 d : ℝ) / (d : ℝ) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro d _
      by_cases hodd : Odd d
      · rw [if_pos hodd]
      · rw [if_neg hodd]
        have h1 : d % 4 ≠ 1 := by
          rcases Nat.not_odd_iff_even.mp hodd with ⟨t, rfl⟩; omega
        have h3 : d % 4 ≠ 3 := by
          rcases Nat.not_odd_iff_even.mp hodd with ⟨t, rfl⟩; omega
        simp [chi4, h1, h3]
    rw [hfilt]
    refine (Finset.sum_bij (fun k _ => 2 * k + 1) ?_ ?_ ?_ ?_).symm
    · intro k hk
      simp only [Finset.mem_range] at hk
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, ⟨k, rfl⟩⟩
    · intro k₁ _ k₂ _ heq; omega
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_Icc] at hd
      rcases hd.2 with ⟨k, rfl⟩
      exact ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
    · intro k _
      have hchi : (chi4 (2 * k + 1) : ℝ) = (-1 : ℝ) ^ k := by
        unfold chi4
        rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · have hmod : (2 * (t + t) + 1) % 4 = 1 := by omega
          have hpow : (-1 : ℝ) ^ (t + t) = 1 := by
            have : t + t = 2 * t := by omega
            rw [this, pow_mul]; norm_num
          rw [if_pos hmod, hpow]; simp
        · have hmod1 : (2 * (2 * t + 1) + 1) % 4 ≠ 1 := by omega
          have hmod3 : (2 * (2 * t + 1) + 1) % 4 = 3 := by omega
          have hpow : (-1 : ℝ) ^ (2 * t + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
          rw [if_neg hmod1, if_pos hmod3, hpow]; simp
      rw [hchi]; push_cast; ring
  rw [hsum_eq]
  have hle := abs_leibnizPartial_sub_pi_div_four_le K
  have hden : (N : ℝ) ≤ 2 * (K : ℝ) + 1 := by exact_mod_cast (by omega : N ≤ 2 * K + 1)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  exact hle.trans (one_div_le_one_div_of_le hN_pos hden)

/-- Dirichlet hyperbola asymptotic for `r1Odd`:
`sum_{n <= Y} r1Odd n = (pi / 8) * Y + O(sqrt Y)`. -/
theorem abs_sum_r1Odd_sub_main_le (Y : ℕ) (hY : 1 ≤ Y) :
    |∑ n ∈ Finset.Icc 1 Y, (r1Odd n : ℝ) - (Real.pi / 8) * (Y : ℝ)| ≤
      6 * Real.sqrt (Y : ℝ) + 2 := by
  set U := Nat.sqrt Y
  have hU_pos : 1 ≤ U := Nat.sqrt_pos.mpr (by omega)
  have hU_le : (U : ℝ) ≤ Real.sqrt (Y : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
    exact_mod_cast Nat.sqrt_le Y
  have hY_lt_U1 : Y < (U + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt Y
  -- Rewrite sum_{n <= Y} r1Odd n = sum_{(d, m) : d*m <= Y, Odd d, Odd m} chi4 d
  have hpair : ∑ n ∈ Finset.Icc 1 Y, (r1Odd n : ℝ) =
      ∑ d ∈ (Finset.Icc 1 Y).filter Odd,
        (chi4 d : ℝ) * (((Finset.Icc 1 (Y / d)).filter Odd).card : ℝ) := by
    have h1 : ∑ n ∈ Finset.Icc 1 Y, (r1Odd n : ℝ) =
        ∑ n ∈ (Finset.Icc 1 Y).filter Odd, ∑ d ∈ n.divisors, (chi4 d : ℝ) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro n _
      unfold r1Odd
      split_ifs with h
      · push_cast; rfl
      · simp
    rw [h1]
    have h2 : ∑ n ∈ (Finset.Icc 1 Y).filter Odd, ∑ d ∈ n.divisors, (chi4 d : ℝ) =
        ∑ d ∈ (Finset.Icc 1 Y).filter Odd,
          ∑ n ∈ ((Finset.Icc 1 Y).filter Odd).filter (fun n => d ∣ n), (chi4 d : ℝ) := by
      have hinner : ∀ n ∈ (Finset.Icc 1 Y).filter Odd,
          ∑ d ∈ n.divisors, (chi4 d : ℝ) =
            ∑ d ∈ (Finset.Icc 1 Y).filter Odd, if d ∣ n then (chi4 d : ℝ) else 0 := by
        intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn
        rw [← Finset.sum_filter]
        congr 1; ext d
        simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
        constructor
        · rintro ⟨hdn, _⟩
          exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hdn (by omega),
            (Nat.le_of_dvd (by omega) hdn).trans hn.1.2⟩, Odd.of_dvd_nat hn.2 hdn⟩, hdn⟩
        · rintro ⟨_, hdn⟩; exact ⟨hdn, by omega⟩
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro d _
      rw [← Finset.sum_filter]
    rw [h2]
    apply Finset.sum_congr rfl; intro d hd
    simp only [Finset.mem_filter, Finset.mem_Icc] at hd
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have hcard : (((Finset.Icc 1 Y).filter Odd).filter (fun n => d ∣ n)).card =
        ((Finset.Icc 1 (Y / d)).filter Odd).card := by
      refine Finset.card_bij (fun n _ => n / d) ?_ ?_ ?_
      · intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
        refine ⟨⟨Nat.div_pos (Nat.le_of_dvd (by omega) hn.2) (by omega),
          Nat.div_le_div_right hn.1.1.2⟩, ?_⟩
        exact Odd.of_dvd_nat hn.1.2 (Nat.div_dvd_of_dvd hn.2)
      · intro n₁ hn₁ n₂ hn₂ heq
        simp only [Finset.mem_filter] at hn₁ hn₂
        rw [← Nat.mul_div_cancel' hn₁.2, ← Nat.mul_div_cancel' hn₂.2, heq]
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_Icc] at hm
        refine ⟨d * m, ?_, Nat.mul_div_right m (by omega)⟩
        simp only [Finset.mem_filter, Finset.mem_Icc]
        have hdm : d * m ≤ Y := by
          have := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mp hm.1.2
          rwa [mul_comm] at this
        exact ⟨⟨⟨by nlinarith, hdm⟩, hd.2.mul hm.2⟩, dvd_mul_right d m⟩
    exact_mod_cast hcard
  -- Split the pair sum into d <= U and d > U (so m <= U)
  set A := ((Finset.Icc 1 Y).filter Odd).filter (fun d => d ≤ U)
  set B := ((Finset.Icc 1 Y).filter Odd).filter (fun d => ¬ d ≤ U)
  have hsplit : ∑ d ∈ (Finset.Icc 1 Y).filter Odd,
        (chi4 d : ℝ) * (((Finset.Icc 1 (Y / d)).filter Odd).card : ℝ) =
      (∑ d ∈ A, (chi4 d : ℝ) * (((Finset.Icc 1 (Y / d)).filter Odd).card : ℝ)) +
      (∑ d ∈ B, (chi4 d : ℝ) * (((Finset.Icc 1 (Y / d)).filter Odd).card : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  -- Helper: |#{m <= M : Odd m} - M/2| <= 1
  have hodd_card : ∀ M : ℕ, |(((Finset.Icc 1 M).filter Odd).card : ℝ) - (M : ℝ) / 2| ≤ 1 := by
    intro M
    have hcard_eq : ((Finset.Icc 1 M).filter Odd).card = (M + 1) / 2 := by
      have : ((Finset.Icc 1 M).filter Odd).card = (Finset.range ((M + 1) / 2)).card := by
        refine Finset.card_bij (fun m _ => (m - 1) / 2) ?_ ?_ ?_
        · intro m hm
          simp only [Finset.mem_filter, Finset.mem_Icc] at hm
          exact Finset.mem_range.mpr (by omega)
        · intro m₁ hm₁ m₂ hm₂ heq
          simp only [Finset.mem_filter, Finset.mem_Icc] at hm₁ hm₂
          rcases hm₁.2 with ⟨k₁, rfl⟩; rcases hm₂.2 with ⟨k₂, rfl⟩; omega
        · intro k hk
          simp only [Finset.mem_range] at hk
          refine ⟨2 * k + 1, ?_, by omega⟩
          simp only [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨by omega, by omega⟩, ⟨k, rfl⟩⟩
      simpa using this
    rw [hcard_eq]
    have h1 : (2 * ((M + 1) / 2) : ℕ) ≤ M + 1 := by omega
    have h2 : M ≤ (2 * ((M + 1) / 2) : ℕ) := by omega
    have h1R : 2 * (((M + 1) / 2 : ℕ) : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast h1
    have h2R : (M : ℝ) ≤ 2 * (((M + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast h2
    rw [abs_le]; constructor <;> linarith
  -- Bound Part A: |sum_{d in A} chi4 d * #{odd m <= Y/d} - (pi/8) Y| <= 4 sqrt Y + 2
  have hA_bound : |(∑ d ∈ A, (chi4 d : ℝ) * (((Finset.Icc 1 (Y / d)).filter Odd).card : ℝ)) -
      (Real.pi / 8) * (Y : ℝ)| ≤ 5 * Real.sqrt (Y : ℝ) + 2 := by
    have hA_eq : A = (Finset.Icc 1 U).filter Odd := by
      ext d; simp only [A, Finset.mem_filter, Finset.mem_Icc]
      have hU_leY : U ≤ Y := Nat.sqrt_le_self Y
      constructor
      · rintro ⟨⟨⟨h1, _⟩, hodd⟩, hle⟩; exact ⟨⟨h1, hle⟩, hodd⟩
      · rintro ⟨⟨h1, hle⟩, hodd⟩; exact ⟨⟨⟨h1, hle.trans hU_leY⟩, hodd⟩, hle⟩
    have hmain_eq : ∑ d ∈ A, (chi4 d : ℝ) * ((Y : ℝ) / (2 * (d : ℝ))) =
        ((Y : ℝ) / 2) * ∑ d ∈ Finset.Icc 1 U, (chi4 d : ℝ) / (d : ℝ) := by
      rw [hA_eq, Finset.mul_sum]
      have hfilt : ∑ d ∈ Finset.Icc 1 U, ((Y : ℝ) / 2) * ((chi4 d : ℝ) / (d : ℝ)) =
          ∑ d ∈ (Finset.Icc 1 U).filter Odd, ((Y : ℝ) / 2) * ((chi4 d : ℝ) / (d : ℝ)) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro d _
        by_cases hodd : Odd d
        · rw [if_pos hodd]
        · rw [if_neg hodd]
          have hev : d % 4 = 0 ∨ d % 4 = 2 := by
            rcases Nat.not_odd_iff_even.mp hodd with ⟨t, rfl⟩; omega
          unfold chi4; rcases hev with h0 | h2 <;> simp [*]
      rw [hfilt]
      apply Finset.sum_congr rfl; intro d _; ring
    have hdiff1 : |(∑ d ∈ A, (chi4 d : ℝ) * (((Finset.Icc 1 (Y / d)).filter Odd).card : ℝ)) -
        ∑ d ∈ A, (chi4 d : ℝ) * ((Y : ℝ) / (2 * (d : ℝ)))| ≤ 2 * (U : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      calc |∑ d ∈ A, ((chi4 d : ℝ) * (((Finset.Icc 1 (Y / d)).filter Odd).card : ℝ) -
              (chi4 d : ℝ) * ((Y : ℝ) / (2 * (d : ℝ))))|
          ≤ ∑ d ∈ A, |(chi4 d : ℝ) * (((Finset.Icc 1 (Y / d)).filter Odd).card : ℝ) -
              (chi4 d : ℝ) * ((Y : ℝ) / (2 * (d : ℝ)))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _d ∈ A, (2 : ℝ) := by
            apply Finset.sum_le_sum; intro d hd
            rw [← mul_sub, abs_mul]
            have hchi1 : |(chi4 d : ℝ)| ≤ 1 := by unfold chi4; split_ifs <;> norm_num
            have hfl : |(((Y / d : ℕ) : ℝ) / 2) - (Y : ℝ) / (2 * (d : ℝ))| ≤ 1 := by
              have hd_pos : (0 : ℝ) < (d : ℝ) := by
                simp only [A, Finset.mem_filter, Finset.mem_Icc] at hd
                exact_mod_cast (by omega : 0 < d)
              have h1 : ((Y / d : ℕ) : ℝ) ≤ (Y : ℝ) / (d : ℝ) := by
                rw [le_div_iff₀ hd_pos]; exact_mod_cast Nat.div_mul_le_self Y d
              have h2 : (Y : ℝ) / (d : ℝ) - 1 ≤ ((Y / d : ℕ) : ℝ) := by
                have hlt : Y < (Y / d + 1) * d := by
                  have hrem := Nat.div_add_mod Y d
                  have hmod := Nat.mod_lt Y (by
                    simp only [A, Finset.mem_filter, Finset.mem_Icc] at hd; omega : 0 < d)
                  nlinarith
                have hltR : (Y : ℝ) < (((Y / d : ℕ) : ℝ) + 1) * (d : ℝ) := by exact_mod_cast hlt
                have := (div_lt_iff₀ hd_pos).mpr hltR
                linarith
              have hdiv_eq : (Y : ℝ) / (2 * (d : ℝ)) = ((Y : ℝ) / (d : ℝ)) / 2 := by ring
              rw [hdiv_eq, abs_le]; constructor <;> linarith
            have htri := abs_sub_le (((Finset.Icc 1 (Y / d)).filter Odd).card : ℝ)
              (((Y / d : ℕ) : ℝ) / 2) ((Y : ℝ) / (2 * (d : ℝ)))
            have htot : |(((Finset.Icc 1 (Y / d)).filter Odd).card : ℝ) -
                (Y : ℝ) / (2 * (d : ℝ))| ≤ 2 := by
              linarith [hodd_card (Y / d)]
            calc |(chi4 d : ℝ)| * |(((Finset.Icc 1 (Y / d)).filter Odd).card : ℝ) -
                    (Y : ℝ) / (2 * (d : ℝ))|
                ≤ 1 * 2 := mul_le_mul hchi1 htot (abs_nonneg _) zero_le_one
              _ = 2 := one_mul 2
        _ = (A.card : ℝ) * 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (U : ℝ) * 2 := by
            apply mul_le_mul_of_nonneg_right _ (by norm_num)
            rw [hA_eq]
            have hc : ((Finset.Icc 1 U).filter Odd).card ≤ (Finset.Icc 1 U).card :=
              Finset.card_le_card (Finset.filter_subset _ _)
            rw [Nat.card_Icc] at hc; exact_mod_cast (by omega : ((Finset.Icc 1 U).filter Odd).card ≤ U)
        _ = 2 * (U : ℝ) := by ring
    have hdiff2 : |((Y : ℝ) / 2) * (∑ d ∈ Finset.Icc 1 U, (chi4 d : ℝ) / (d : ℝ)) -
        (Real.pi / 8) * (Y : ℝ)| ≤ Real.sqrt (Y : ℝ) + 2 := by
      have hfac : ((Y : ℝ) / 2) * (∑ d ∈ Finset.Icc 1 U, (chi4 d : ℝ) / (d : ℝ)) -
          (Real.pi / 8) * (Y : ℝ) =
          ((Y : ℝ) / 2) * ((∑ d ∈ Finset.Icc 1 U, (chi4 d : ℝ) / (d : ℝ)) - Real.pi / 4) := by
        ring
      rw [hfac, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Y : ℝ) / 2)]
      have hchi_b := abs_sum_chi4_div_sub_pi_div_four_le U hU_pos
      have hU_posR : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU_pos
      have hY_div_U : (Y : ℝ) / (2 * (U : ℝ)) ≤ Real.sqrt (Y : ℝ) + 2 := by
        have hY_le : (Y : ℝ) ≤ ((U : ℝ) + 1) ^ 2 := by exact_mod_cast hY_lt_U1.le
        have h1 : (Y : ℝ) / (2 * (U : ℝ)) ≤ ((U : ℝ) + 1) ^ 2 / (2 * (U : ℝ)) :=
          div_le_div_of_nonneg_right hY_le (by positivity)
        have h2 : ((U : ℝ) + 1) ^ 2 / (2 * (U : ℝ)) = (U : ℝ) / 2 + 1 + 1 / (2 * (U : ℝ)) := by
          field_simp; ring
        have h3 : 1 / (2 * (U : ℝ)) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [(by exact_mod_cast hU_pos : (1 : ℝ) ≤ (U : ℝ))]
        linarith
      calc ((Y : ℝ) / 2) * |∑ d ∈ Finset.Icc 1 U, (chi4 d : ℝ) / (d : ℝ) - Real.pi / 4|
          ≤ ((Y : ℝ) / 2) * (1 / (U : ℝ)) := mul_le_mul_of_nonneg_left hchi_b (by positivity)
        _ = (Y : ℝ) / (2 * (U : ℝ)) := by ring
        _ ≤ Real.sqrt (Y : ℝ) + 2 := hY_div_U
    have htri := abs_sub_le
      (∑ d ∈ A, (chi4 d : ℝ) * (((Finset.Icc 1 (Y / d)).filter Odd).card : ℝ))
      (∑ d ∈ A, (chi4 d : ℝ) * ((Y : ℝ) / (2 * (d : ℝ))))
      ((Real.pi / 8) * (Y : ℝ))
    rw [hmain_eq] at htri hdiff1
    linarith
  -- Bound Part B by swapping to m <= U
  have hB_bound : |∑ d ∈ B, (chi4 d : ℝ) * (((Finset.Icc 1 (Y / d)).filter Odd).card : ℝ)| ≤
      Real.sqrt (Y : ℝ) := by
    have hswap : ∑ d ∈ B, (chi4 d : ℝ) * (((Finset.Icc 1 (Y / d)).filter Odd).card : ℝ) =
        ∑ m ∈ (Finset.Icc 1 U).filter Odd, ∑ d ∈ Finset.Icc (U + 1) (Y / m), (chi4 d : ℝ) := by
      have h1 : ∑ d ∈ B, (chi4 d : ℝ) * (((Finset.Icc 1 (Y / d)).filter Odd).card : ℝ) =
          ∑ d ∈ B, ∑ m ∈ (Finset.Icc 1 (Y / d)).filter Odd, (chi4 d : ℝ) := by
        apply Finset.sum_congr rfl; intro d _
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [h1]
      have h2 : ∑ d ∈ B, ∑ m ∈ (Finset.Icc 1 (Y / d)).filter Odd, (chi4 d : ℝ) =
          ∑ d ∈ B, ∑ m ∈ (Finset.Icc 1 U).filter Odd,
            if d * m ≤ Y then (chi4 d : ℝ) else 0 := by
        apply Finset.sum_congr rfl; intro d hd
        simp only [B, Finset.mem_filter, Finset.mem_Icc] at hd
        rw [← Finset.sum_filter]
        congr 1; ext m
        simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hm1, hmd⟩, hm_odd⟩
          have hdm : d * m ≤ Y := by
            have := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mp hmd
            rwa [mul_comm] at this
          have hmU : m ≤ U := by
            by_contra hgt
            have : (U + 1) ^ 2 ≤ d * m := by
              rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
            omega
          exact ⟨⟨⟨hm1, hmU⟩, hm_odd⟩, hdm⟩
        · rintro ⟨⟨⟨hm1, _⟩, hm_odd⟩, hdm⟩
          have hmd : m ≤ Y / d := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by rwa [mul_comm])
          exact ⟨⟨hm1, hmd⟩, hm_odd⟩
      rw [h2, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      rw [← Finset.sum_filter]
      have h3 : ∑ d ∈ Finset.Icc (U + 1) (Y / m), (chi4 d : ℝ) =
          ∑ d ∈ (Finset.Icc (U + 1) (Y / m)).filter Odd, (chi4 d : ℝ) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro d _
        by_cases hodd : Odd d
        · rw [if_pos hodd]
        · rw [if_neg hodd]
          have hev : d % 4 = 0 ∨ d % 4 = 2 := by
            rcases Nat.not_odd_iff_even.mp hodd with ⟨t, rfl⟩; omega
          unfold chi4; rcases hev with h0 | h2 <;> simp [*]
      rw [h3]
      congr 1; ext d
      simp only [B, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨⟨⟨_, _⟩, hodd⟩, hgt⟩, hdm⟩
        exact ⟨⟨by omega, (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr hdm⟩, hodd⟩
      · rintro ⟨⟨hgt, hdm⟩, hodd⟩
        have hdm' : d * m ≤ Y := (Nat.le_div_iff_mul_le (by omega : 0 < m)).mp hdm
        exact ⟨⟨⟨⟨by omega, by nlinarith⟩, hodd⟩, by omega⟩, hdm'⟩
    rw [hswap]
    calc |∑ m ∈ (Finset.Icc 1 U).filter Odd, ∑ d ∈ Finset.Icc (U + 1) (Y / m), (chi4 d : ℝ)|
        ≤ ∑ m ∈ (Finset.Icc 1 U).filter Odd, |∑ d ∈ Finset.Icc (U + 1) (Y / m), (chi4 d : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m ∈ (Finset.Icc 1 U).filter Odd, (1 : ℝ) :=
          Finset.sum_le_sum (fun m _ => abs_sum_chi4_Icc_le_one _ _)
      _ = (((Finset.Icc 1 U).filter Odd).card : ℝ) := by simp
      _ ≤ (U : ℝ) := by
          have hc : ((Finset.Icc 1 U).filter Odd).card ≤ (Finset.Icc 1 U).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
          rw [Nat.card_Icc] at hc; exact_mod_cast (by omega : ((Finset.Icc 1 U).filter Odd).card ≤ U)
      _ ≤ Real.sqrt (Y : ℝ) := hU_le
  rw [hpair, hsplit]
  have hre : (∑ d ∈ A, (chi4 d : ℝ) * (((Finset.Icc 1 (Y / d)).filter Odd).card : ℝ)) +
      (∑ d ∈ B, (chi4 d : ℝ) * (((Finset.Icc 1 (Y / d)).filter Odd).card : ℝ)) -
      (Real.pi / 8) * (Y : ℝ) =
      ((∑ d ∈ A, (chi4 d : ℝ) * (((Finset.Icc 1 (Y / d)).filter Odd).card : ℝ)) -
        (Real.pi / 8) * (Y : ℝ)) +
      (∑ d ∈ B, (chi4 d : ℝ) * (((Finset.Icc 1 (Y / d)).filter Odd).card : ℝ)) := by ring
  rw [hre]
  exact (abs_add_le _ _).trans (by linarith)

/-- Exact Type I asymptotic for `fiModelWeight` on odd squarefree moduli `d`. -/
private lemma fiModelWeight_e_term_bound {Y d e : ℕ} (hY : 1 ≤ Y) (hd1 : 1 ≤ d)
    (hodd : Odd d) (hsqf : Squarefree d) (hYd : d ≤ Y) (he : e ∈ d.divisors) :
    |(∑ k ∈ (Finset.Icc 1 (Nat.sqrt ((Y / d) / e))).filter (fun k => Odd k ∧ Nat.Coprime k d),
        (ArithmeticFunction.moebius k : ℝ) *
          ∑ q ∈ Finset.Icc 1 ((Y / d) / (e * k ^ 2)), (r1Odd q : ℝ)) -
      (Real.pi / 8) * ((Y : ℝ) / ((d : ℝ) * (e : ℝ))) *
        ((8 / Real.pi ^ 2) / ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ) ^ 2))| ≤
    18 * Real.sqrt ((Y : ℝ) / (d : ℝ)) * (Real.log (Y : ℝ) + 1) + 4 := by
  have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hY_posR : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
  have hlogY_nn : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg (by exact_mod_cast hY)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  set M := Y / d
  have hM_pos : 1 ≤ M := Nat.div_pos hYd (by omega)
  have hM_le : (M : ℝ) ≤ (Y : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ hd_posR]; exact_mod_cast Nat.div_mul_le_self Y d
  set P2 : ℝ := ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ) ^ 2)
  have hP2_pos : 0 < P2 := by
    apply Finset.prod_pos; intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
    have : 1 / (p : ℝ) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    linarith
  set C_d : ℝ := (8 / Real.pi ^ 2) / P2
  change |(∑ k ∈ (Finset.Icc 1 (Nat.sqrt (M / e))).filter (fun k => Odd k ∧ Nat.Coprime k d),
      (ArithmeticFunction.moebius k : ℝ) *
        ∑ q ∈ Finset.Icc 1 (M / (e * k ^ 2)), (r1Odd q : ℝ)) -
    (Real.pi / 8) * ((Y : ℝ) / ((d : ℝ) * (e : ℝ))) * C_d| ≤
    18 * Real.sqrt ((Y : ℝ) / (d : ℝ)) * (Real.log (Y : ℝ) + 1) + 4
  have he_dvd : e ∣ d := (Nat.mem_divisors.mp he).1
  have he_pos : 1 ≤ e := Nat.pos_of_dvd_of_pos he_dvd (by omega)
  have he_posR : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he_pos
  have he_ge1R : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he_pos
  set K := Nat.sqrt (M / e)
  by_cases hK0 : K = 0
  · -- M / e = 0, so Y / (d * e) < 2
    have hMe0 : M / e = 0 := by
      by_contra hne
      have h1 : 1 ≤ Nat.sqrt (M / e) := Nat.sqrt_pos.mpr (Nat.pos_of_ne_zero hne)
      have hK_def : K = Nat.sqrt (M / e) := rfl
      omega
    have hM_lt_e : M < e := by
      by_contra hge
      have h1 : 1 ≤ M / e := Nat.div_pos (by omega) he_pos
      omega
    have hYde_le : (Y : ℝ) / ((d : ℝ) * (e : ℝ)) ≤ 2 := by
      have h1 : (Y : ℝ) / (d : ℝ) < (M : ℝ) + 1 := by
        have hlt : Y < (M + 1) * d := by
          have hM_def : M = Y / d := rfl
          have hda := Nat.div_add_mod Y d
          have hmod := Nat.mod_lt Y (by omega : 0 < d)
          nlinarith
        have hltR : (Y : ℝ) < ((M : ℝ) + 1) * (d : ℝ) := by exact_mod_cast hlt
        exact (div_lt_iff₀ hd_posR).mpr hltR
      have h2 : (M : ℝ) + 1 ≤ (e : ℝ) := by exact_mod_cast hM_lt_e
      have h3 : (Y : ℝ) / ((d : ℝ) * (e : ℝ)) = ((Y : ℝ) / (d : ℝ)) / (e : ℝ) := by ring
      rw [h3, div_le_iff₀ he_posR]; linarith
    rw [hK0, Finset.Icc_eq_empty (by omega), Finset.filter_empty, Finset.sum_empty,
      zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    have hCd_le : (Real.pi / 8) * C_d ≤ 2 := by
      dsimp only [C_d]
      have hP2_ge : (1 : ℝ) / 2 ≤ P2 := by
        -- prod_{p|d, p odd} (1 - 1/p^2) >= prod_{n>=2} (1 - 1/n^2) >= 1/2
        -- Even simpler: use 1 - sum_{p|d} 1/p^2 or bound via 8/pi^2 / P2 <= 2
        -- Actually (1 - 1/p^2) >= 1 - 1/(p*(p-1)) for odd p >= 3; use direct telescoping!
        have hprod_ge : ∀ s : Finset ℕ, (∀ p ∈ s, 3 ≤ p) →
            1 - ∑ p ∈ s, (1 : ℝ) / (p : ℝ) ^ 2 ≤ ∏ p ∈ s, (1 - 1 / (p : ℝ) ^ 2) := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro _; simp
          | @insert a t ha ih =>
            intro hall
            rw [Finset.sum_insert ha, Finset.prod_insert ha]
            have ha3 : (3 : ℝ) ≤ (a : ℝ) := by
              exact_mod_cast hall a (Finset.mem_insert_self a t)
            have h1a : 0 ≤ 1 - 1 / (a : ℝ) ^ 2 := by
              have : 1 / (a : ℝ) ^ 2 ≤ 1 / 9 :=
                one_div_le_one_div_of_le (by norm_num) (by nlinarith)
              linarith
            have hih := ih (fun p hp => hall p (Finset.mem_insert_of_mem hp))
            have hsum_nn : 0 ≤ ∑ p ∈ t, (1 : ℝ) / (p : ℝ) ^ 2 :=
              Finset.sum_nonneg (fun _ _ => by positivity)
            have hterm_nn : 0 ≤ (1 : ℝ) / (a : ℝ) ^ 2 := by positivity
            nlinarith
        have hsum_le : ∑ p ∈ d.primeFactors, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / 2 := by
          have hsub : d.primeFactors ⊆ Finset.Icc 3 (max d 3) := by
            intro p hp
            have hpr := (Nat.mem_primeFactors.mp hp).1
            have hp_dvd := (Nat.mem_primeFactors.mp hp).2.1
            have hp_odd : Odd p := Odd.of_dvd_nat hodd hp_dvd
            have hp3 : 3 ≤ p := by
              rcases hp_odd with ⟨t, ht⟩; have := hpr.two_le; omega
            exact Finset.mem_Icc.mpr ⟨hp3, le_trans (Nat.le_of_dvd (by omega) hp_dvd) (le_max_left _ _)⟩
          have hle1 := Finset.sum_le_sum_of_subset_of_nonneg
            (f := fun p : ℕ => (1 : ℝ) / (p : ℝ) ^ 2) hsub (fun _ _ _ => by positivity)
          have htele : ∀ N : ℕ, 3 ≤ N →
              ∑ n ∈ Finset.Icc 3 N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / 2 - 1 / (N : ℝ) := by
            intro N hN3
            induction N, hN3 using Nat.le_induction with
            | base => simp; norm_num
            | succ m hm ihm =>
              have hsp : Finset.Icc 3 (m + 1) = insert (m + 1) (Finset.Icc 3 m) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hsp, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
              have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
              have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤
                  1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
                push_cast
                have : 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) = 1 / ((m : ℝ) * ((m : ℝ) + 1)) := by
                  field_simp; ring
                rw [this]
                exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
              linarith
          have h3 := htele (max d 3) (le_max_right _ _)
          have : (0 : ℝ) ≤ 1 / ((max d 3 : ℕ) : ℝ) := by positivity
          linarith
        have h3all : ∀ p ∈ d.primeFactors, 3 ≤ p := by
          intro p hp
          have hpr := (Nat.mem_primeFactors.mp hp).1
          have hp_odd := Odd.of_dvd_nat hodd (Nat.mem_primeFactors.mp hp).2.1
          rcases hp_odd with ⟨t, ht⟩; have := hpr.two_le; omega
        linarith [hprod_ge d.primeFactors h3all]
      have h1 : (Real.pi / 8) * ((8 / Real.pi ^ 2) / P2) = 1 / (Real.pi * P2) := by
        field_simp [hpi_pos.ne', hP2_pos.ne']
      rw [h1, div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_gt_three, hP2_ge]
    have hprod_le : (Real.pi / 8) * ((Y : ℝ) / ((d : ℝ) * (e : ℝ))) * C_d ≤ 4 := by
      have : (Real.pi / 8) * ((Y : ℝ) / ((d : ℝ) * (e : ℝ))) * C_d =
          ((Real.pi / 8) * C_d) * ((Y : ℝ) / ((d : ℝ) * (e : ℝ))) := by ring
      rw [this]
      calc ((Real.pi / 8) * C_d) * ((Y : ℝ) / ((d : ℝ) * (e : ℝ)))
          ≤ 2 * 2 := mul_le_mul hCd_le hYde_le (by positivity) (by norm_num)
        _ = 4 := by norm_num
    have hnn : 0 ≤ 18 * Real.sqrt ((Y : ℝ) / (d : ℝ)) * (Real.log (Y : ℝ) + 1) := by positivity
    linarith only [hprod_le, hnn]
  · have hK_pos : 1 ≤ K := by omega
    have hK_posR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
    have hK_le : (K : ℝ) ≤ Real.sqrt ((Y : ℝ) / (d : ℝ)) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (by positivity), sq]
      have h1 : K * K ≤ M / e := Nat.sqrt_le (M / e)
      have h2 : M / e ≤ M := Nat.div_le_self M e
      exact (by exact_mod_cast (h1.trans h2) : (K : ℝ) * (K : ℝ) ≤ (M : ℝ)).trans hM_le
    set Sk := (Finset.Icc 1 K).filter (fun k => Odd k ∧ Nat.Coprime k d)
    -- Step 1: replace inner r1Odd sum by (pi/8) * (M / (e * k^2))
    have hstep1 : |(∑ k ∈ Sk, (ArithmeticFunction.moebius k : ℝ) *
          ∑ q ∈ Finset.Icc 1 (M / (e * k ^ 2)), (r1Odd q : ℝ)) -
        ∑ k ∈ Sk, (ArithmeticFunction.moebius k : ℝ) *
          ((Real.pi / 8) * ((Y : ℝ) / ((d : ℝ) * (e : ℝ) * (k : ℝ) ^ 2)))| ≤
        10 * Real.sqrt ((Y : ℝ) / (d : ℝ)) * (Real.log (Y : ℝ) + 1) := by
      rw [← Finset.sum_sub_distrib]
      calc |∑ k ∈ Sk, ((ArithmeticFunction.moebius k : ℝ) *
              ∑ q ∈ Finset.Icc 1 (M / (e * k ^ 2)), (r1Odd q : ℝ) -
            (ArithmeticFunction.moebius k : ℝ) *
              ((Real.pi / 8) * ((Y : ℝ) / ((d : ℝ) * (e : ℝ) * (k : ℝ) ^ 2))))|
          ≤ ∑ k ∈ Sk, |(ArithmeticFunction.moebius k : ℝ) *
              (∑ q ∈ Finset.Icc 1 (M / (e * k ^ 2)), (r1Odd q : ℝ) -
                (Real.pi / 8) * ((Y : ℝ) / ((d : ℝ) * (e : ℝ) * (k : ℝ) ^ 2)))| := by
            have := Finset.abs_sum_le_sum_abs (f := fun k =>
              (ArithmeticFunction.moebius k : ℝ) *
                ∑ q ∈ Finset.Icc 1 (M / (e * k ^ 2)), (r1Odd q : ℝ) -
              (ArithmeticFunction.moebius k : ℝ) *
                ((Real.pi / 8) * ((Y : ℝ) / ((d : ℝ) * (e : ℝ) * (k : ℝ) ^ 2)))) Sk
            refine this.trans (le_of_eq (Finset.sum_congr rfl (fun k _ => by rw [← mul_sub])))
        _ ≤ ∑ k ∈ Sk, (10 * Real.sqrt ((Y : ℝ) / (d : ℝ)) / (k : ℝ)) := by
            apply Finset.sum_le_sum; intro k hk
            rw [abs_mul]
            have hmu1 := abs_moebius_le_one k
            simp only [Sk, Finset.mem_filter, Finset.mem_Icc] at hk
            have hk_pos : 1 ≤ k := hk.1.1
            have hk_posR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
            have hk2_le : k ^ 2 ≤ M / e := by
              have h1 : k ≤ K := hk.1.2
              calc k ^ 2 ≤ K ^ 2 := Nat.pow_le_pow_left h1 2
                _ = K * K := sq K
                _ ≤ M / e := Nat.sqrt_le _
            set Q := M / (e * k ^ 2)
            have hq_pos : 1 ≤ Q := by
              have hQ_def : Q = M / e / k ^ 2 := (Nat.div_div_eq_div_mul M e (k ^ 2)).symm
              rw [hQ_def]
              exact Nat.div_pos hk2_le (pow_pos hk_pos 2)
            have hr1 := abs_sum_r1Odd_sub_main_le Q hq_pos
            have hq_le : (Q : ℝ) ≤ (Y : ℝ) / ((d : ℝ) * (e : ℝ) * (k : ℝ) ^ 2) := by
              have h1 : e * k ^ 2 * Q ≤ M := Nat.mul_div_le M (e * k ^ 2)
              have h2 : (Q : ℝ) ≤ (M : ℝ) / ((e : ℝ) * (k : ℝ) ^ 2) := by
                rw [le_div_iff₀ (by positivity)]
                have : (Q : ℝ) * ((e : ℝ) * (k : ℝ) ^ 2) =
                    ((e * k ^ 2 * Q : ℕ) : ℝ) := by push_cast; ring
                rw [this]; exact_mod_cast h1
              calc (Q : ℝ)
                  ≤ (M : ℝ) / ((e : ℝ) * (k : ℝ) ^ 2) := h2
                _ ≤ ((Y : ℝ) / (d : ℝ)) / ((e : ℝ) * (k : ℝ) ^ 2) :=
                    div_le_div_of_nonneg_right hM_le (by positivity)
                _ = (Y : ℝ) / ((d : ℝ) * (e : ℝ) * (k : ℝ) ^ 2) := by ring
            have hfl_diff : |(Real.pi / 8) * (Q : ℝ) -
                (Real.pi / 8) * ((Y : ℝ) / ((d : ℝ) * (e : ℝ) * (k : ℝ) ^ 2))| ≤ 2 := by
              have hlt : Y < (M + 1) * d := by
                have hM_def : M = Y / d := rfl
                have hda := Nat.div_add_mod Y d
                have hmod := Nat.mod_lt Y (by omega : 0 < d)
                nlinarith
              have hlt2 : M < (Q + 1) * (e * k ^ 2) := by
                have hQ_def : Q = M / (e * k ^ 2) := rfl
                have hda := Nat.div_add_mod M (e * k ^ 2)
                have hmod := Nat.mod_lt M (Nat.mul_pos he_pos (pow_pos hk_pos 2))
                nlinarith
              have hY_ub : (Y : ℝ) / ((d : ℝ) * (e : ℝ) * (k : ℝ) ^ 2) ≤ (Q : ℝ) + 2 := by
                have h1 : (Y : ℝ) / (d : ℝ) ≤ (M : ℝ) + 1 := by
                  rw [div_le_iff₀ hd_posR]; exact_mod_cast hlt.le
                have h2 : (M : ℝ) / ((e : ℝ) * (k : ℝ) ^ 2) ≤ (Q : ℝ) + 1 := by
                  rw [div_le_iff₀ (by positivity)]
                  have : ((Q : ℝ) + 1) * ((e : ℝ) * (k : ℝ) ^ 2) =
                      (((Q + 1) * (e * k ^ 2) : ℕ) : ℝ) := by push_cast; ring
                  rw [this]; exact_mod_cast hlt2.le
                have h3 : 1 / ((e : ℝ) * (k : ℝ) ^ 2) ≤ 1 := by
                  rw [div_le_one (by positivity)]
                  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
                  exact one_le_mul_of_one_le_of_one_le he_ge1R (one_le_pow₀ hk1)
                have h4 : (Y : ℝ) / ((d : ℝ) * (e : ℝ) * (k : ℝ) ^ 2) =
                    ((Y : ℝ) / (d : ℝ)) / ((e : ℝ) * (k : ℝ) ^ 2) := by ring
                rw [h4]
                calc ((Y : ℝ) / (d : ℝ)) / ((e : ℝ) * (k : ℝ) ^ 2)
                    ≤ ((M : ℝ) + 1) / ((e : ℝ) * (k : ℝ) ^ 2) :=
                      div_le_div_of_nonneg_right h1 (by positivity)
                  _ = (M : ℝ) / ((e : ℝ) * (k : ℝ) ^ 2) + 1 / ((e : ℝ) * (k : ℝ) ^ 2) := by ring
                  _ ≤ (Q : ℝ) + 1 + 1 := by linarith only [h2, h3]
                  _ = (Q : ℝ) + 2 := by ring
              rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.pi / 8)]
              have hsub_abs : |(Q : ℝ) -
                  (Y : ℝ) / ((d : ℝ) * (e : ℝ) * (k : ℝ) ^ 2)| ≤ 2 := by
                rw [abs_le]; constructor <;> linarith only [hq_le, hY_ub]
              have hpi8 : Real.pi / 8 ≤ 1 := by linarith only [Real.pi_lt_four]
              calc (Real.pi / 8) * |(Q : ℝ) -
                      (Y : ℝ) / ((d : ℝ) * (e : ℝ) * (k : ℝ) ^ 2)|
                  ≤ 1 * 2 := mul_le_mul hpi8 hsub_abs (abs_nonneg _) zero_le_one
                _ = 2 := one_mul 2
            have hsqrt_q : Real.sqrt (Q : ℝ) ≤
                Real.sqrt ((Y : ℝ) / (d : ℝ)) / (k : ℝ) := by
              have h1 : Real.sqrt (Q : ℝ) ≤
                  Real.sqrt ((Y : ℝ) / ((d : ℝ) * (e : ℝ) * (k : ℝ) ^ 2)) :=
                Real.sqrt_le_sqrt hq_le
              have h2 : (Y : ℝ) / ((d : ℝ) * (e : ℝ) * (k : ℝ) ^ 2) ≤
                  ((Y : ℝ) / (d : ℝ)) / (k : ℝ) ^ 2 := by
                have hre : (Y : ℝ) / ((d : ℝ) * (e : ℝ) * (k : ℝ) ^ 2) =
                    ((Y : ℝ) / (d : ℝ)) / ((e : ℝ) * (k : ℝ) ^ 2) := by ring
                rw [hre]
                exact div_le_div_of_nonneg_left (by positivity) (by positivity)
                  (le_mul_of_one_le_left (sq_nonneg _) he_ge1R)
              have h3 : Real.sqrt (((Y : ℝ) / (d : ℝ)) / (k : ℝ) ^ 2) =
                  Real.sqrt ((Y : ℝ) / (d : ℝ)) / (k : ℝ) := by
                rw [Real.sqrt_div (by positivity), Real.sqrt_sq hk_posR.le]
              exact h1.trans ((Real.sqrt_le_sqrt h2).trans h3.le)
            have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt ((Y : ℝ) / (d : ℝ)) / (k : ℝ) := by
              rw [le_div_iff₀ hk_posR, one_mul]
              exact (by exact_mod_cast hk.1.2 : (k : ℝ) ≤ (K : ℝ)).trans hK_le
            have htri := abs_sub_le
              (∑ q ∈ Finset.Icc 1 Q, (r1Odd q : ℝ))
              ((Real.pi / 8) * (Q : ℝ))
              ((Real.pi / 8) * ((Y : ℝ) / ((d : ℝ) * (e : ℝ) * (k : ℝ) ^ 2)))
            have htot : |∑ q ∈ Finset.Icc 1 Q, (r1Odd q : ℝ) -
                (Real.pi / 8) * ((Y : ℝ) / ((d : ℝ) * (e : ℝ) * (k : ℝ) ^ 2))| ≤
                10 * Real.sqrt ((Y : ℝ) / (d : ℝ)) / (k : ℝ) := by
              have hre_div : 10 * Real.sqrt ((Y : ℝ) / (d : ℝ)) / (k : ℝ) =
                  10 * (Real.sqrt ((Y : ℝ) / (d : ℝ)) / (k : ℝ)) := by ring
              linarith only [hr1, hfl_diff, hsqrt_q, h1_le_sqrt, htri, hre_div]
            calc |(ArithmeticFunction.moebius k : ℝ)| *
                  |∑ q ∈ Finset.Icc 1 Q, (r1Odd q : ℝ) -
                    (Real.pi / 8) * ((Y : ℝ) / ((d : ℝ) * (e : ℝ) * (k : ℝ) ^ 2))|
                ≤ 1 * (10 * Real.sqrt ((Y : ℝ) / (d : ℝ)) / (k : ℝ)) :=
                  mul_le_mul hmu1 htot (abs_nonneg _) zero_le_one
              _ = 10 * Real.sqrt ((Y : ℝ) / (d : ℝ)) / (k : ℝ) := one_mul _
        _ = (10 * Real.sqrt ((Y : ℝ) / (d : ℝ))) * ∑ k ∈ Sk, (1 : ℝ) / (k : ℝ) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
        _ ≤ (10 * Real.sqrt ((Y : ℝ) / (d : ℝ))) * (Real.log (Y : ℝ) + 1) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have hsub : Sk ⊆ Finset.Icc 1 K := Finset.filter_subset _ _
            have h1 := Finset.sum_le_sum_of_subset_of_nonneg
              (f := fun k : ℕ => (1 : ℝ) / (k : ℝ)) hsub (fun _ _ _ => by positivity)
            have h2 := sum_Icc_one_div_le_log_add_one K hK_pos
            have hK_leY : (K : ℝ) ≤ (Y : ℝ) := by
              exact_mod_cast (Nat.sqrt_le_self (M / e) |>.trans (Nat.div_le_self M e) |>.trans
                (Nat.div_le_self Y d))
            have hlog_le : Real.log (K : ℝ) ≤ Real.log (Y : ℝ) :=
              Real.log_le_log hK_posR hK_leY
            linarith only [h1, h2, hlog_le]
    -- Step 2: tail of odd coprime moebius / k^2 via abs_sum_odd_coprime_moebius_div_sq_sub_le
    have hstep2 : |(∑ k ∈ Sk, (ArithmeticFunction.moebius k : ℝ) *
          ((Real.pi / 8) * ((Y : ℝ) / ((d : ℝ) * (e : ℝ) * (k : ℝ) ^ 2)))) -
        (Real.pi / 8) * ((Y : ℝ) / ((d : ℝ) * (e : ℝ))) * C_d| ≤
        8 * Real.sqrt ((Y : ℝ) / (d : ℝ)) + 4 := by
      have hfac : (∑ k ∈ Sk, (ArithmeticFunction.moebius k : ℝ) *
            ((Real.pi / 8) * ((Y : ℝ) / ((d : ℝ) * (e : ℝ) * (k : ℝ) ^ 2)))) -
          (Real.pi / 8) * ((Y : ℝ) / ((d : ℝ) * (e : ℝ))) * C_d =
          ((Real.pi / 8) * ((Y : ℝ) / ((d : ℝ) * (e : ℝ)))) *
            ((∑ k ∈ Sk, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2) - C_d) := by
        rw [mul_sub, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl; intro k _; ring
      rw [hfac, abs_mul, abs_of_nonneg (by positivity)]
      have htail : |∑ k ∈ Sk, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2 - C_d| ≤
          2 / (K : ℝ) := by
        dsimp only [Sk, C_d, P2]
        rw [div_eq_mul_inv, ← Finset.prod_inv_distrib]
        exact abs_sum_odd_coprime_moebius_div_sq_sub_le hsqf hodd K hK_pos
      have hYde_K : (Real.pi / 8) * ((Y : ℝ) / ((d : ℝ) * (e : ℝ))) * (2 / (K : ℝ)) ≤
          8 * Real.sqrt ((Y : ℝ) / (d : ℝ)) + 4 := by
        have hMe_lt : M / e < (K + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt (M / e)
        have hY_lt : (Y : ℝ) / ((d : ℝ) * (e : ℝ)) ≤ ((K : ℝ) + 1) ^ 2 + 2 := by
          have h1 : Y < (M + 1) * d := by
            have hM_def : M = Y / d := rfl
            have hda := Nat.div_add_mod Y d
            have hmod := Nat.mod_lt Y (by omega : 0 < d)
            nlinarith only [hM_def, hda, hmod]
          have h2 : M < (M / e + 1) * e := by
            have hda := Nat.div_add_mod M e
            have hmod := Nat.mod_lt M (by omega : 0 < e)
            nlinarith only [hda, hmod]
          have h1R : (Y : ℝ) / (d : ℝ) ≤ (M : ℝ) + 1 := by
            rw [div_le_iff₀ hd_posR]; exact_mod_cast h1.le
          have h2R : (M : ℝ) / (e : ℝ) ≤ ((M / e : ℕ) : ℝ) + 1 := by
            rw [div_le_iff₀ he_posR]; exact_mod_cast h2.le
          have h3R : ((M / e : ℕ) : ℝ) ≤ ((K : ℝ) + 1) ^ 2 := by exact_mod_cast hMe_lt.le
          have h4R : (1 : ℝ) / (e : ℝ) ≤ 1 := by rw [div_le_one he_posR]; exact he_ge1R
          have hre : (Y : ℝ) / ((d : ℝ) * (e : ℝ)) = ((Y : ℝ) / (d : ℝ)) / (e : ℝ) := by ring
          rw [hre]
          calc ((Y : ℝ) / (d : ℝ)) / (e : ℝ)
              ≤ ((M : ℝ) + 1) / (e : ℝ) := div_le_div_of_nonneg_right h1R he_posR.le
            _ = (M : ℝ) / (e : ℝ) + 1 / (e : ℝ) := by ring
            _ ≤ ((K : ℝ) + 1) ^ 2 + 2 := by linarith only [h2R, h3R, h4R]
        have hK1_le : (((K : ℝ) + 1) ^ 2 + 2) * (2 / (K : ℝ)) ≤ 8 * (K : ℝ) + 4 := by
          have h1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_pos
          have h2 : (1 : ℝ) / (K : ℝ) ≤ 1 := by rw [div_le_one hK_posR]; exact h1
          have hre : (((K : ℝ) + 1) ^ 2 + 2) * (2 / (K : ℝ)) =
              2 * (K : ℝ) + 4 + 6 * (1 / (K : ℝ)) := by field_simp; ring
          rw [hre]; linarith only [h1, h2]
        have hpi8 : Real.pi / 8 ≤ 1 := by linarith only [Real.pi_lt_four]
        calc (Real.pi / 8) * ((Y : ℝ) / ((d : ℝ) * (e : ℝ))) * (2 / (K : ℝ))
            ≤ 1 * (((K : ℝ) + 1) ^ 2 + 2) * (2 / (K : ℝ)) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact mul_le_mul hpi8 hY_lt (by positivity) zero_le_one
          _ = (((K : ℝ) + 1) ^ 2 + 2) * (2 / (K : ℝ)) := by ring
          _ ≤ 8 * (K : ℝ) + 4 := hK1_le
          _ ≤ 8 * Real.sqrt ((Y : ℝ) / (d : ℝ)) + 4 := by linarith only [hK_le]
      calc (Real.pi / 8) * ((Y : ℝ) / ((d : ℝ) * (e : ℝ))) *
            |∑ k ∈ Sk, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2 - C_d|
          ≤ (Real.pi / 8) * ((Y : ℝ) / ((d : ℝ) * (e : ℝ))) * (2 / (K : ℝ)) :=
            mul_le_mul_of_nonneg_left htail (by positivity)
        _ ≤ 8 * Real.sqrt ((Y : ℝ) / (d : ℝ)) + 4 := hYde_K
    have htri := abs_sub_le
      (∑ k ∈ Sk, (ArithmeticFunction.moebius k : ℝ) *
        ∑ q ∈ Finset.Icc 1 (M / (e * k ^ 2)), (r1Odd q : ℝ))
      (∑ k ∈ Sk, (ArithmeticFunction.moebius k : ℝ) *
        ((Real.pi / 8) * ((Y : ℝ) / ((d : ℝ) * (e : ℝ) * (k : ℝ) ^ 2))))
      ((Real.pi / 8) * ((Y : ℝ) / ((d : ℝ) * (e : ℝ))) * C_d)
    have h8le : 8 * Real.sqrt ((Y : ℝ) / (d : ℝ)) ≤
        8 * Real.sqrt ((Y : ℝ) / (d : ℝ)) * (Real.log (Y : ℝ) + 1) := by
      have hsq_nn : 0 ≤ Real.sqrt ((Y : ℝ) / (d : ℝ)) := Real.sqrt_nonneg _
      nlinarith only [hsq_nn, hlogY_nn]
    linarith only [htri, hstep1, hstep2, h8le]

theorem abs_sum_fiModelWeight_dvd_sub_main_le {Y d : ℕ} (hY : 1 ≤ Y) (hd1 : 1 ≤ d)
    (hodd : Odd d) (hsqf : Squarefree d) :
    |∑ m ∈ Finset.Icc 1 (Y / d), (fiModelWeight (d * m) : ℝ) -
        fiLocalDensity d * ((Y : ℝ) / Real.pi)| ≤
      (18 * (rho d : ℝ) * (d.divisors.card : ℝ)) * Real.sqrt ((Y : ℝ) / (d : ℝ)) *
        (Real.log (Y : ℝ) + 1) + 4 * (rho d : ℝ) * (d.divisors.card : ℝ) := by
  have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hY_posR : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
  have hlogY_nn : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg (by exact_mod_cast hY)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  by_cases hYd : Y < d
  · -- Empty sum: Y / d = 0, and fiLocalDensity d * (Y / pi) <= rho d * sqrt (Y / d)
    have hdiv0 : Y / d = 0 := Nat.div_eq_of_lt hYd
    rw [hdiv0, Finset.Icc_eq_empty (by omega), Finset.sum_empty, zero_sub, abs_neg,
      abs_of_nonneg (mul_nonneg (fiLocalDensity_nonneg d) (by positivity))]
    have hloc_le : fiLocalDensity d ≤ (rho d : ℝ) / (d : ℝ) := by
      have hd2 : d % 2 ≠ 0 := by have := Nat.odd_iff.mp hodd; omega
      have h1 : fiLocalDensity d = ∏ p ∈ d.primeFactors, (rho p : ℝ) / ((p : ℝ) + 1) := by
        unfold fiLocalDensity
        have hc : ¬ (d = 0 ∨ d % 2 = 0) := by omega
        simp only [hc, ↓reduceIte]
      rw [h1]
      have hrho_prod : (rho d : ℝ) = ∏ p ∈ d.primeFactors, (rho p : ℝ) := by
        rw [rho_squarefree_eq_prod hsqf, Nat.cast_prod]
      have hd_prod : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
        have h := Nat.prod_primeFactors_of_squarefree hsqf
        conv_lhs => rw [← h]
        rw [Nat.cast_prod]
      rw [hrho_prod, hd_prod, ← Finset.prod_div_distrib]
      have hprod_le : ∀ s : Finset ℕ, (∀ p ∈ s, 0 < p) →
          ∏ p ∈ s, (rho p : ℝ) / ((p : ℝ) + 1) ≤ ∏ p ∈ s, (rho p : ℝ) / (p : ℝ) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | @insert a t hat ih =>
          intro hall
          rw [Finset.prod_insert hat, Finset.prod_insert hat]
          have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast hall a (Finset.mem_insert_self a t)
          have ha_le : (rho a : ℝ) / ((a : ℝ) + 1) ≤ (rho a : ℝ) / (a : ℝ) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) ha_pos (by linarith)
          have ht_le := ih (fun p hp => hall p (Finset.mem_insert_of_mem hp))
          have ht_nn : 0 ≤ ∏ p ∈ t, (rho p : ℝ) / ((p : ℝ) + 1) :=
            Finset.prod_nonneg (fun p _ => div_nonneg (Nat.cast_nonneg _) (by positivity))
          exact mul_le_mul ha_le ht_le ht_nn (div_nonneg (Nat.cast_nonneg _) ha_pos.le)
      exact hprod_le d.primeFactors (fun p hp => (Nat.mem_primeFactors.mp hp).1.pos)
    have hYd_le1 : (Y : ℝ) / (d : ℝ) ≤ 1 := by
      rw [div_le_one hd_posR]; exact_mod_cast hYd.le
    have htau_ge1 : (1 : ℝ) ≤ (d.divisors.card : ℝ) := by
      have h1 : 1 ∈ d.divisors := Nat.mem_divisors.mpr ⟨one_dvd d, by omega⟩
      exact_mod_cast Finset.one_le_card.mpr ⟨1, h1⟩
    calc fiLocalDensity d * ((Y : ℝ) / Real.pi)
        ≤ ((rho d : ℝ) / (d : ℝ)) * ((Y : ℝ) / Real.pi) :=
          mul_le_mul_of_nonneg_right hloc_le (by positivity)
      _ = (rho d : ℝ) * ((Y : ℝ) / (d : ℝ)) / Real.pi := by ring
      _ ≤ (rho d : ℝ) * 1 / 1 := by
          apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hYd_le1 (Nat.cast_nonneg _))
            zero_lt_one (by linarith [Real.pi_gt_three])
      _ = (rho d : ℝ) := by ring
      _ ≤ (rho d : ℝ) * (d.divisors.card : ℝ) :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) htau_ge1
      _ ≤ (18 * (rho d : ℝ) * (d.divisors.card : ℝ)) * Real.sqrt ((Y : ℝ) / (d : ℝ)) *
            (Real.log (Y : ℝ) + 1) + 4 * (rho d : ℝ) * (d.divisors.card : ℝ) := by
          have h1 : 0 ≤ (18 * (rho d : ℝ) * (d.divisors.card : ℝ)) *
              Real.sqrt ((Y : ℝ) / (d : ℝ)) * (Real.log (Y : ℝ) + 1) := by positivity
          have h2 : 0 ≤ (rho d : ℝ) * (d.divisors.card : ℝ) := by positivity
          linarith only [h1, h2]
  · push_neg at hYd
    set M := Y / d
    have hM_pos : 1 ≤ M := Nat.div_pos hYd (by omega)
    have hM_le : (M : ℝ) ≤ (Y : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hd_posR]; exact_mod_cast Nat.div_mul_le_self Y d
    -- Expand sum_{m <= M} fiModelWeight (d * m) via fiModelWeight_mul_sqf_eq_sum
    have hexpand : ∑ m ∈ Finset.Icc 1 M, (fiModelWeight (d * m) : ℝ) =
        (rho d : ℝ) * ∑ e ∈ d.divisors, (ArithmeticFunction.moebius e : ℝ) *
          ∑ k ∈ (Finset.Icc 1 (Nat.sqrt (M / e))).filter (fun k => Odd k ∧ Nat.Coprime k d),
            (ArithmeticFunction.moebius k : ℝ) *
              ∑ q ∈ Finset.Icc 1 (M / (e * k ^ 2)), (r1Odd q : ℝ) := by
      have hterm : ∀ m ∈ Finset.Icc 1 M,
          (fiModelWeight (d * m) : ℝ) = (rho d : ℝ) *
            ∑ e ∈ d.divisors, (ArithmeticFunction.moebius e : ℝ) *
              ∑ k ∈ m.divisors.filter (fun k => Odd k ∧ Nat.Coprime k d ∧ e * k ^ 2 ∣ m),
                (ArithmeticFunction.moebius k : ℝ) * (r1Odd (m / (e * k ^ 2)) : ℝ) := by
        intro m hm
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hZ := fiModelWeight_mul_sqf_eq_sum hodd hsqf hm1
        have hR : ((fiModelWeight (d * m) : ℤ) : ℝ) = (((rho d : ℤ) * fiConvInner d m : ℤ) : ℝ) := by
          exact_mod_cast hZ
        unfold fiConvInner at hR
        push_cast at hR
        exact hR
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro e he
      rw [← Finset.mul_sum]
      congr 1
      have he_pos : 1 ≤ e := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp he).1 (by omega)
      -- Swap m and k
      have hinner : ∀ m ∈ Finset.Icc 1 M,
          ∑ k ∈ m.divisors.filter (fun k => Odd k ∧ Nat.Coprime k d ∧ e * k ^ 2 ∣ m),
            (ArithmeticFunction.moebius k : ℝ) * (r1Odd (m / (e * k ^ 2)) : ℝ) =
          ∑ k ∈ (Finset.Icc 1 (Nat.sqrt (M / e))).filter (fun k => Odd k ∧ Nat.Coprime k d),
            if e * k ^ 2 ∣ m then
              (ArithmeticFunction.moebius k : ℝ) * (r1Odd (m / (e * k ^ 2)) : ℝ) else 0 := by
        intro m hm
        simp only [Finset.mem_Icc] at hm
        rw [← Finset.sum_filter]
        congr 1; ext k
        simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨hk_m, _⟩, hodd_k, hcop_k, hek_m⟩
          have hk_pos : 1 ≤ k := Nat.pos_of_dvd_of_pos hk_m (by omega)
          have hk2_le : k ^ 2 ≤ M / e := by
            rw [Nat.le_div_iff_mul_le (by omega)]
            have hle : e * k ^ 2 ≤ m := Nat.le_of_dvd (by omega) hek_m
            nlinarith
          exact ⟨⟨⟨hk_pos, Nat.le_sqrt.mpr (by rw [← sq]; exact hk2_le)⟩, hodd_k, hcop_k⟩, hek_m⟩
        · rintro ⟨⟨⟨hk1, _⟩, hodd_k, hcop_k⟩, hek_m⟩
          have hk_m : k ∣ m := ((dvd_pow_self k (by norm_num)).trans (dvd_mul_left _ e)).trans hek_m
          exact ⟨⟨hk_m, by omega⟩, hodd_k, hcop_k, hek_m⟩
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk
      rw [← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_bij (fun m _ => m / (e * k ^ 2)) ?_ ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
        have hek_pos : 0 < e * k ^ 2 := Nat.mul_pos he_pos (pow_pos hk.1.1 2)
        exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hm.2) hek_pos, Nat.div_le_div_right hm.1.2⟩
      · intro m₁ hm₁ m₂ hm₂ heq
        simp only [Finset.mem_filter] at hm₁ hm₂
        rw [← Nat.mul_div_cancel' hm₁.2, ← Nat.mul_div_cancel' hm₂.2, heq]
      · intro q hq
        simp only [Finset.mem_Icc] at hq
        have hek_pos : 0 < e * k ^ 2 := Nat.mul_pos he_pos (pow_pos hk.1.1 2)
        refine ⟨e * k ^ 2 * q, ?_, Nat.mul_div_right q hek_pos⟩
        simp only [Finset.mem_filter, Finset.mem_Icc]
        have hle : e * k ^ 2 * q ≤ M := by
          have := (Nat.le_div_iff_mul_le hek_pos).mp hq.2; rwa [mul_comm] at this
        exact ⟨⟨by nlinarith, hle⟩, dvd_mul_right _ q⟩
      · intro _ _; rfl
    -- Now approximate each e-term by (pi/8) * (Y / (d * e)) * (8 / pi^2) / prod_{p|d} (1 - 1/p^2)
    set P2 : ℝ := ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ) ^ 2)
    have hP2_pos : 0 < P2 := by
      apply Finset.prod_pos; intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
      have : 1 / (p : ℝ) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      linarith
    set C_d : ℝ := (8 / Real.pi ^ 2) / P2
    have hmain_id : (rho d : ℝ) *
        (∑ e ∈ d.divisors, (ArithmeticFunction.moebius e : ℝ) *
          ((Real.pi / 8) * ((Y : ℝ) / ((d : ℝ) * (e : ℝ))) * C_d)) =
        fiLocalDensity d * ((Y : ℝ) / Real.pi) := by
      have hfactor : ∑ e ∈ d.divisors, (ArithmeticFunction.moebius e : ℝ) *
            ((Real.pi / 8) * ((Y : ℝ) / ((d : ℝ) * (e : ℝ))) * C_d) =
          ((Real.pi / 8) * C_d * ((Y : ℝ) / (d : ℝ))) *
            ∑ e ∈ d.divisors, (ArithmeticFunction.moebius e : ℝ) / (e : ℝ) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro e _; ring
      rw [hfactor, sum_moebius_div_eq_totient_div hsqf]
      have hloc_eq : fiLocalDensity d =
          ((rho d : ℝ) / (d : ℝ)) * ((Nat.totient d : ℝ) / (d : ℝ)) / P2 := by
        rw [fiLocalDensity_eq_rho_mul_phi_inv hsqf hodd, Finset.prod_inv_distrib, ← div_eq_mul_inv]
      rw [hloc_eq]
      dsimp only [C_d]
      field_simp [hpi_pos.ne', hP2_pos.ne', hd_posR.ne']
    have he_bound : ∀ e ∈ d.divisors,
        |(∑ k ∈ (Finset.Icc 1 (Nat.sqrt (M / e))).filter (fun k => Odd k ∧ Nat.Coprime k d),
            (ArithmeticFunction.moebius k : ℝ) *
              ∑ q ∈ Finset.Icc 1 (M / (e * k ^ 2)), (r1Odd q : ℝ)) -
          (Real.pi / 8) * ((Y : ℝ) / ((d : ℝ) * (e : ℝ))) * C_d| ≤
        18 * Real.sqrt ((Y : ℝ) / (d : ℝ)) * (Real.log (Y : ℝ) + 1) + 4 :=
      fun e he => fiModelWeight_e_term_bound hY hd1 hodd hsqf hYd he
    -- Sum he_bound over e in d.divisors
    rw [hexpand, ← hmain_id, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
      ← Finset.sum_sub_distrib]
    have hsum_err : |∑ e ∈ d.divisors, ((ArithmeticFunction.moebius e : ℝ) *
          (∑ k ∈ (Finset.Icc 1 (Nat.sqrt (M / e))).filter (fun k => Odd k ∧ Nat.Coprime k d),
            (ArithmeticFunction.moebius k : ℝ) *
              ∑ q ∈ Finset.Icc 1 (M / (e * k ^ 2)), (r1Odd q : ℝ)) -
          (ArithmeticFunction.moebius e : ℝ) *
            ((Real.pi / 8) * ((Y : ℝ) / ((d : ℝ) * (e : ℝ))) * C_d))| ≤
        (d.divisors.card : ℝ) * (18 * Real.sqrt ((Y : ℝ) / (d : ℝ)) * (Real.log (Y : ℝ) + 1) + 4) := by
      calc |∑ e ∈ d.divisors, _|
          ≤ ∑ e ∈ d.divisors, |(ArithmeticFunction.moebius e : ℝ) *
              ((∑ k ∈ (Finset.Icc 1 (Nat.sqrt (M / e))).filter (fun k => Odd k ∧ Nat.Coprime k d),
                (ArithmeticFunction.moebius k : ℝ) *
                  ∑ q ∈ Finset.Icc 1 (M / (e * k ^ 2)), (r1Odd q : ℝ)) -
                (Real.pi / 8) * ((Y : ℝ) / ((d : ℝ) * (e : ℝ))) * C_d)| := by
            have := Finset.abs_sum_le_sum_abs (f := fun e =>
              (ArithmeticFunction.moebius e : ℝ) *
                (∑ k ∈ (Finset.Icc 1 (Nat.sqrt (M / e))).filter (fun k => Odd k ∧ Nat.Coprime k d),
                  (ArithmeticFunction.moebius k : ℝ) *
                    ∑ q ∈ Finset.Icc 1 (M / (e * k ^ 2)), (r1Odd q : ℝ)) -
              (ArithmeticFunction.moebius e : ℝ) *
                ((Real.pi / 8) * ((Y : ℝ) / ((d : ℝ) * (e : ℝ))) * C_d)) d.divisors
            refine this.trans (le_of_eq (Finset.sum_congr rfl (fun e _ => by rw [← mul_sub])))
        _ ≤ ∑ _e ∈ d.divisors, (18 * Real.sqrt ((Y : ℝ) / (d : ℝ)) * (Real.log (Y : ℝ) + 1) + 4) := by
            apply Finset.sum_le_sum; intro e he
            rw [abs_mul]
            calc |(ArithmeticFunction.moebius e : ℝ)| * _
                ≤ 1 * (18 * Real.sqrt ((Y : ℝ) / (d : ℝ)) * (Real.log (Y : ℝ) + 1) + 4) :=
                  mul_le_mul (abs_moebius_le_one e) (he_bound e he) (abs_nonneg _) zero_le_one
              _ = _ := one_mul _
        _ = (d.divisors.card : ℝ) * (18 * Real.sqrt ((Y : ℝ) / (d : ℝ)) * (Real.log (Y : ℝ) + 1) + 4) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    calc (rho d : ℝ) * |∑ e ∈ d.divisors, _|
        ≤ (rho d : ℝ) * ((d.divisors.card : ℝ) *
            (18 * Real.sqrt ((Y : ℝ) / (d : ℝ)) * (Real.log (Y : ℝ) + 1) + 4)) :=
          mul_le_mul_of_nonneg_left hsum_err (Nat.cast_nonneg _)
      _ = (18 * (rho d : ℝ) * (d.divisors.card : ℝ)) * Real.sqrt ((Y : ℝ) / (d : ℝ)) *
            (Real.log (Y : ℝ) + 1) + 4 * (rho d : ℝ) * (d.divisors.card : ℝ) := by ring

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
