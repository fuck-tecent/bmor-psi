import Mathlib

theorem Conjectures.OddPerfect.SigmaDistinctSourceMultiplicity : (by
  classical
  exact
    ∀ N : ℕ, Odd N → N.Perfect →
      let P := N.primeFactors
      let Q := insert 2 P
      let S := fun p : ℕ => (p^(N.factorization p)).divisors.sum id
      let c := fun q : ℕ => (P.filter (fun p => q ∣ S p)).card
      (∀ q ∈ Q, 1 ≤ c q ∧ c q ≤ (2*N).factorization q) ∧
      (∏ p ∈ P, (S p).primeFactors.prod id) =
        (2 * P.prod id) * ∏ q ∈ Q, q^(c q - 1) ∧
      ((∀ q ∈ Q, c q = (2*N).factorization q) ↔
        ∀ p ∈ P, Squarefree (S p))) := by
  classical
  intro N ho hn P Q S c
  have hn0 : N ≠ 0 := hn.2.ne'
  have hM0 : 2*N ≠ 0 := mul_ne_zero (by decide) hn0
  have hS0 : ∀ p ∈ P, S p ≠ 0 := by
    intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    have h1 : 1 ≤ S p := by
      dsimp [S]
      rw [Nat.sum_divisors_prime_pow pp]
      have hh := Finset.single_le_sum (fun k _ => Nat.zero_le (p^k))
        (Finset.mem_range.mpr (Nat.succ_pos (N.factorization p)))
      simpa using hh
    omega
  have hprod : (∏ p ∈ P, S p) = 2*N := by
    rw [← (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn, Nat.sum_divisors hn0]
    apply Finset.prod_congr rfl
    intro p hp
    exact Nat.sum_divisors_prime_pow (Nat.prime_of_mem_primeFactors hp)
  have hQ : Q = (2*N).primeFactors := by
    dsimp [Q, P]
    rw [Nat.primeFactors_mul (by decide) hn0, Nat.prime_two.primeFactors]
    simp
  have hqp : ∀ q ∈ Q, q.Prime := by
    intro q hq
    rw [hQ] at hq
    exact Nat.prime_of_mem_primeFactors hq
  have hsdvd : ∀ p ∈ P, S p ∣ 2*N := by
    intro p hp
    rw [← hprod]
    exact Finset.dvd_prod_of_mem S hp
  have hsub : ∀ p ∈ P, (S p).primeFactors ⊆ Q := by
    intro p hp
    rw [hQ]
    exact Nat.primeFactors_mono (hsdvd p hp) hM0
  have hval (q : ℕ) : (2*N).factorization q = ∑ p ∈ P, (S p).factorization q := by
    rw [← hprod, Nat.factorization_prod_apply hS0]
  have hcount (q : ℕ) : c q = ∑ p ∈ P, if q ∣ S p then 1 else 0 := by
    simpa [c] using (Finset.sum_boole (R := ℕ) (fun p => q ∣ S p) P).symm
  have hterm : ∀ q ∈ Q, ∀ p ∈ P,
      (if q ∣ S p then 1 else 0) ≤ (S p).factorization q := by
    intro q hq p hp
    split_ifs with hd
    · exact ((hqp q hq).dvd_iff_one_le_factorization (hS0 p hp)).mp hd
    · exact Nat.zero_le _
  have hbounds : ∀ q ∈ Q, 1 ≤ c q ∧ c q ≤ (2*N).factorization q := by
    intro q hq
    have he : (P.filter (fun p => q ∣ S p)).Nonempty := by
      by_contra he
      have hz : ∑ p ∈ P, (S p).factorization q = 0 := by
        apply Finset.sum_eq_zero
        intro p hp
        exact Nat.factorization_eq_zero_of_not_dvd
          (fun hd => he ⟨p, Finset.mem_filter.mpr ⟨hp, hd⟩⟩)
      have hpos : 0 < (2*N).factorization q :=
        (hqp q hq).factorization_pos_of_dvd hM0 (Nat.dvd_of_mem_primeFactors (hQ ▸ hq))
      rw [hval q, hz] at hpos
      omega
    refine ⟨Finset.card_pos.mpr he, ?_⟩
    rw [hcount, hval]
    exact Finset.sum_le_sum (hterm q hq)
  refine ⟨hbounds, ?_, ?_⟩
  · have hrad (p : ℕ) (hp : p ∈ P) :
        (S p).primeFactors.prod id = ∏ q ∈ Q, if q ∣ S p then q else 1 := by
      have he : Q.filter (fun q => q ∣ S p) = (S p).primeFactors := by
        ext q
        constructor
        · intro hq
          obtain ⟨hqq, hd⟩ := Finset.mem_filter.mp hq
          exact (hqp q hqq).mem_primeFactors hd (hS0 p hp)
        · intro hq
          exact Finset.mem_filter.mpr ⟨hsub p hp hq, Nat.dvd_of_mem_primeFactors hq⟩
      rw [← Finset.prod_filter, he]
      rfl
    have h2 : 2 ∉ P := by
      intro hp
      exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hp))
    have hbase : (∏ q ∈ Q, q) = 2 * P.prod id := by
      dsimp [Q]
      rw [Finset.prod_insert h2]
      rfl
    calc
      (∏ p ∈ P, (S p).primeFactors.prod id) =
          ∏ p ∈ P, ∏ q ∈ Q, if q ∣ S p then q else 1 :=
        Finset.prod_congr rfl hrad
      _ = ∏ q ∈ Q, ∏ p ∈ P, if q ∣ S p then q else 1 := Finset.prod_comm
      _ = ∏ q ∈ Q, q^(c q) := by
        apply Finset.prod_congr rfl
        intro q hq
        rw [← Finset.prod_filter, Finset.prod_const]
      _ = (∏ q ∈ Q, q) * ∏ q ∈ Q, q^(c q - 1) := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro q hq
        rw [← pow_succ', Nat.sub_add_cancel (hbounds q hq).1]
      _ = (2 * P.prod id) * ∏ q ∈ Q, q^(c q - 1) := by rw [hbase]
  · constructor
    · intro he p hp
      apply Nat.squarefree_of_factorization_le_one (hS0 p hp)
      intro q
      by_cases hq : q ∈ Q
      · have hsum : (∑ r ∈ P, if q ∣ S r then 1 else 0) =
            ∑ r ∈ P, (S r).factorization q := by
          rw [← hcount, ← hval, he q hq]
        have hpoint := (Finset.sum_eq_sum_iff_of_le (hterm q hq)).mp hsum p hp
        rw [← hpoint]
        split_ifs <;> omega
      · have hz : (S p).factorization q = 0 := by
          apply Finsupp.notMem_support_iff.mp
          exact fun hx => hq (hsub p hp hx)
        omega
    · intro he q hq
      rw [hcount, hval]
      apply Finset.sum_congr rfl
      intro p hp
      by_cases hd : q ∣ S p
      · rw [if_pos hd]
        exact (Nat.factorization_eq_one_of_squarefree (he p hp) (hqp q hq) hd).symm
      · rw [if_neg hd, Nat.factorization_eq_zero_of_not_dvd hd]

