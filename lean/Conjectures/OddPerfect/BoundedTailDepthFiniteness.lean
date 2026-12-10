import Mathlib
import Conjectures.OddPerfect.RoughStartRadicalPrefix

namespace OddPerfectBoundedTailDepthAux

private lemma sigma_eq (n : ℕ) : n.divisors.sum id = ArithmeticFunction.sigma 1 n := by
  simp [ArithmeticFunction.sigma_apply]

private lemma sigma_mul_of_coprime {a b : ℕ} (h : a.Coprime b) :
    (a * b).divisors.sum id = a.divisors.sum id * b.divisors.sum id := by
  rw [sigma_eq, sigma_eq, sigma_eq]
  exact (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime h

private lemma coprime_prime_pow_of_ne {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    (p ^ a).Coprime (q ^ b) :=
  ((Nat.coprime_primes hp hq).2 hne).pow a b

private lemma coprime_prod_of_disjoint {S T : Finset ℕ} {f : ℕ → ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hT : ∀ q ∈ T, q.Prime) (hdisj : Disjoint S T) :
    (∏ p ∈ S, p ^ f p).Coprime (∏ q ∈ T, q ^ f q) := by
  refine Nat.Coprime.prod_left ?_
  intro p hp
  refine Nat.Coprime.prod_right ?_
  intro q hq
  have hne : p ≠ q := by
    intro h
    subst h
    exact Finset.disjoint_left.mp hdisj hp hq
  exact coprime_prime_pow_of_ne (hS p hp) (hT q hq) hne

private lemma sigma_prod_prime_pow (S : Finset ℕ) (f : ℕ → ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p ^ f p).divisors.sum id = ∏ p ∈ S, (p ^ f p).divisors.sum id := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_prime : a.Prime := hS a (Finset.mem_insert_self a s)
    have hs_prime : ∀ p ∈ s, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hcop : (a ^ f a).Coprime (∏ p ∈ s, p ^ f p) := by
      refine Nat.Coprime.prod_right ?_
      intro q hq
      have hne : a ≠ q := by
        intro h
        subst h
        exact ha hq
      exact coprime_prime_pow_of_ne ha_prime (hs_prime q hq) hne
    rw [sigma_mul_of_coprime hcop, ih hs_prime]

private lemma prod_prime_pow_dvd_of_forall_dvd (S : Finset ℕ) (f : ℕ → ℕ) (m : ℕ)
    (hS : ∀ p ∈ S, p.Prime) (hdvd : ∀ p ∈ S, p ^ f p ∣ m) :
    (∏ p ∈ S, p ^ f p) ∣ m := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_prime : a.Prime := hS a (Finset.mem_insert_self a s)
    have hs_prime : ∀ p ∈ s, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert ha]
    have hcop : (a ^ f a).Coprime (∏ p ∈ s, p ^ f p) := by
      refine Nat.Coprime.prod_right ?_
      intro q hq
      have hne : a ≠ q := by
        intro h
        subst h
        exact ha hq
      exact coprime_prime_pow_of_ne ha_prime (hs_prime q hq) hne
    exact hcop.mul_dvd_of_dvd_of_dvd
      (hdvd a (Finset.mem_insert_self a s))
      (ih hs_prime (fun p hp => hdvd p (Finset.mem_insert_of_mem hp)))

private lemma le_sigma_of_pos {m : ℕ} (hm : 0 < m) : m ≤ m.divisors.sum id := by
  have hmem : m ∈ m.divisors := Nat.mem_divisors.mpr ⟨dvd_refl m, hm.ne'⟩
  simpa using Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hmem

private lemma prod_prime_pow_pos (S : Finset ℕ) (f : ℕ → ℕ) (hS : ∀ p ∈ S, p.Prime) :
    0 < ∏ p ∈ S, p ^ f p := by
  refine Finset.prod_pos ?_
  intro p hp
  exact pow_pos (hS p hp).pos _

private lemma prime_not_dvd_prod {q : ℕ} (hq : q.Prime) (S : Finset ℕ) (g : ℕ → ℕ)
    (h : ∀ r ∈ S, ¬ q ∣ g r) : ¬ q ∣ ∏ r ∈ S, g r := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact hq.not_dvd_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    intro hdvd
    rcases hq.dvd_mul.mp hdvd with h1 | h2
    · exact h a (Finset.mem_insert_self a s) h1
    · exact ih (fun r hr => h r (Finset.mem_insert_of_mem hr)) h2

private lemma prod_pow_le_prod_pow_const (S : Finset ℕ) (f : ℕ → ℕ) (E : ℕ)
    (hS : ∀ p ∈ S, 0 < p) (hf : ∀ p ∈ S, f p ≤ E) :
    (∏ p ∈ S, p ^ f p) ≤ (∏ p ∈ S, p) ^ E := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_pow]
    exact Nat.mul_le_mul
      (Nat.pow_le_pow_right (hS a (Finset.mem_insert_self a s)) (hf a (Finset.mem_insert_self a s)))
      (ih (fun p hp => hS p (Finset.mem_insert_of_mem hp))
        (fun p hp => hf p (Finset.mem_insert_of_mem hp)))

private lemma mem_primeFactors_ge_five {n p : ℕ} (hodd : Odd n) (hnot3 : ¬ 3 ∣ n)
    (hp_mem : p ∈ n.primeFactors) : 5 ≤ p ∧ p.Prime := by
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
  have hp_odd : Odd p := hodd.of_dvd_nat hp_dvd
  have hp_ne3 : p ≠ 3 := by
    intro h
    subst h
    exact hnot3 hp_dvd
  have h2 : 2 ≤ p := hp.two_le
  rcases hp_odd with ⟨m, hm⟩
  exact ⟨by omega, hp⟩

end OddPerfectBoundedTailDepthAux

open OddPerfectBoundedTailDepthAux

theorem Conjectures.OddPerfect.BoundedTailDepthFiniteness : (
by
  classical
  exact
    let sigma := fun n : ℕ => n.divisors.sum id
    let density := fun A : Finset ℕ => ∏ p ∈ A, (1 - (1 : ℚ) / p)
    ∀ n k E h : ℕ, Odd n → n.Perfect → ¬ 3 ∣ n →
      ∀ (A : Finset ℕ) (hne : A.Nonempty),
        A ⊆ n.primeFactors →
        (∀ p ∈ n.primeFactors, ∀ q ∈ A, p ≤ q → p ∈ A) →
        density A ≤ 1/2 → (1/2 : ℚ) < density (A.erase (A.max' hne)) →
        A.card ≤ k → (∀ p ∈ A, n.factorization p ≤ E) →
        ∀ layer : ℕ → ℕ,
          (∀ q ∈ n.primeFactors \ A, layer q < h) →
          (∀ r ∈ n.primeFactors \ A, ∀ q ∈ n.primeFactors \ A,
            q ∣ sigma (r^(n.factorization r)) → layer r < layer q) →
          let M := ∏ p ∈ A, p^(n.factorization p)
          2*n ≤ (2*M)^(2^h) ∧ (M : ℝ) ≤ (8/5 : ℝ)^(E*2^k)
) := by
  classical
  dsimp only
  intro n k E h hodd hperf hnot3 A hne hAsub _ hleQ hgtQ hcard hexp layer hlayer_lt hlayer_edge
  let sigma : ℕ → ℕ := fun m => m.divisors.sum id
  let M : ℕ := ∏ p ∈ A, p ^ (n.factorization p)
  have hn_pos : 0 < n := hperf.2
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hsig_n : sigma n = 2 * n := (Nat.perfect_iff_sum_divisors_eq_two_mul hn_pos).1 hperf
  have hn_prod : ∏ p ∈ n.primeFactors, p ^ (n.factorization p) = n := by
    have h1 := Nat.prod_factorization_pow_eq_self hn_ne
    rw [Finsupp.prod, Nat.support_factorization] at h1
    exact h1
  have hpf_prime : ∀ p ∈ n.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  let S : ℕ → Finset ℕ := fun j => A ∪ (n.primeFactors \ A).filter (fun q => layer q < j)
  let P : ℕ → ℕ := fun j => ∏ p ∈ S j, p ^ (n.factorization p)
  have hS_sub : ∀ j, S j ⊆ n.primeFactors := by
    intro j p hp
    rcases Finset.mem_union.mp hp with hpA | hpF
    · exact hAsub hpA
    · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hpF).1).1
  have hS_zero : S 0 = A := by
    ext p
    simp only [S, Finset.mem_union, Finset.mem_filter, Nat.not_lt_zero, and_false, or_false]
  have hP_zero : P 0 = M := by
    dsimp only [P, M]
    rw [hS_zero]
  have hS_h : S h = n.primeFactors := by
    ext p
    simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro (hpA | ⟨⟨hp, _⟩, _⟩)
      · exact hAsub hpA
      · exact hp
    · intro hp
      by_cases hpA : p ∈ A
      · exact Or.inl hpA
      · exact Or.inr ⟨⟨hp, hpA⟩, hlayer_lt p (Finset.mem_sdiff.mpr ⟨hp, hpA⟩)⟩
  have hP_h : P h = n := by
    dsimp only [P]
    rw [hS_h, hn_prod]
  have hstep : ∀ j, 2 * P (j + 1) ≤ (2 * P j) ^ 2 := by
    intro j
    let L : Finset ℕ := (n.primeFactors \ A).filter (fun q => layer q = j)
    let N : ℕ := ∏ q ∈ L, q ^ (n.factorization q)
    let Rset : Finset ℕ := n.primeFactors \ S j
    let R : ℕ := ∏ r ∈ Rset, r ^ (n.factorization r)
    have hS_succ : S (j + 1) = S j ∪ L := by
      ext p
      simp only [S, L, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro (hpA | ⟨hpD, hlt⟩)
        · exact Or.inl (Or.inl hpA)
        · by_cases heq : layer p = j
          · exact Or.inr ⟨hpD, heq⟩
          · exact Or.inl (Or.inr ⟨hpD, by omega⟩)
      · rintro ((hpA | ⟨hpD, hlt⟩) | ⟨hpD, heq⟩)
        · exact Or.inl hpA
        · exact Or.inr ⟨hpD, by omega⟩
        · exact Or.inr ⟨hpD, by omega⟩
    have hSL_disj : Disjoint (S j) L := by
      rw [Finset.disjoint_left]
      intro p hpS hpL
      have hpL' := Finset.mem_filter.mp hpL
      have hpD := Finset.mem_sdiff.mp hpL'.1
      rcases Finset.mem_union.mp hpS with hpA | hpF
      · exact hpD.2 hpA
      · have hlt := (Finset.mem_filter.mp hpF).2
        omega
    have hP_succ : P (j + 1) = P j * N := by
      dsimp only [P, N]
      rw [hS_succ, Finset.prod_union hSL_disj]
    have hSR_disj : Disjoint Rset (S j) := by
      rw [Finset.disjoint_left]
      intro p hpR hpS
      exact (Finset.mem_sdiff.mp hpR).2 hpS
    have hSR_union : Rset ∪ S j = n.primeFactors := by
      ext p
      simp only [Rset, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro (⟨hp, _⟩ | hpS)
        · exact hp
        · exact hS_sub j hpS
      · intro hp
        by_cases hpS : p ∈ S j
        · exact Or.inr hpS
        · exact Or.inl ⟨hp, hpS⟩
    have hn_split : R * P j = n := by
      dsimp only [R, P]
      rw [← Finset.prod_union hSR_disj, hSR_union, hn_prod]
    have hR_prime : ∀ r ∈ Rset, r.Prime := fun r hr => hpf_prime r (Finset.mem_sdiff.mp hr).1
    have hSj_prime : ∀ p ∈ S j, p.Prime := fun p hp => hpf_prime p (hS_sub j hp)
    have hL_prime : ∀ q ∈ L, q.Prime :=
      fun q hq => hpf_prime q (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).1
    have hcop_RP : R.Coprime (P j) := coprime_prod_of_disjoint hR_prime hSj_prime hSR_disj
    have hsig_split : sigma R * sigma (P j) = 2 * n := by
      change R.divisors.sum id * (P j).divisors.sum id = 2 * n
      rw [← sigma_mul_of_coprime hcop_RP, hn_split]
      exact hsig_n
    have hR_pos : 0 < R := prod_prime_pow_pos Rset (fun r => n.factorization r) hR_prime
    have hPj_pos : 0 < P j := prod_prime_pow_pos (S j) (fun p => n.factorization p) hSj_prime
    have hR_le_sigR : R ≤ sigma R := le_sigma_of_pos hR_pos
    have hmul_le : R * sigma (P j) ≤ R * (2 * P j) := by
      calc R * sigma (P j) ≤ sigma R * sigma (P j) := Nat.mul_le_mul_right _ hR_le_sigR
        _ = 2 * n := hsig_split
        _ = 2 * (R * P j) := by rw [hn_split]
        _ = R * (2 * P j) := by ring
    have hsig_Pj_le : sigma (P j) ≤ 2 * P j := Nat.le_of_mul_le_mul_left hmul_le hR_pos
    have hsig_R_prod : sigma R = ∏ r ∈ Rset, sigma (r ^ (n.factorization r)) :=
      sigma_prod_prime_pow Rset (fun r => n.factorization r) hR_prime
    have hN_dvd : N ∣ sigma (P j) := by
      refine prod_prime_pow_dvd_of_forall_dvd L (fun q => n.factorization q) (sigma (P j))
        hL_prime ?_
      intro q hqL
      have hq_prime : q.Prime := hL_prime q hqL
      have hq_filt := Finset.mem_filter.mp hqL
      have hq_sdiff : q ∈ n.primeFactors \ A := hq_filt.1
      have hq_layer : layer q = j := hq_filt.2
      have hq_not_dvd_sigR : ¬ q ∣ sigma R := by
        rw [hsig_R_prod]
        refine prime_not_dvd_prod hq_prime Rset (fun r => sigma (r ^ (n.factorization r))) ?_
        intro r hrR hdvd_rq
        have hr_sdiff_Sj := Finset.mem_sdiff.mp hrR
        have hr_pf : r ∈ n.primeFactors := hr_sdiff_Sj.1
        have hr_not_Sj : r ∉ S j := hr_sdiff_Sj.2
        have hr_not_A : r ∉ A := fun hrA => hr_not_Sj (Finset.mem_union.mpr (Or.inl hrA))
        have hr_sdiff_A : r ∈ n.primeFactors \ A := Finset.mem_sdiff.mpr ⟨hr_pf, hr_not_A⟩
        have hlt : layer r < layer q := hlayer_edge r hr_sdiff_A q hq_sdiff hdvd_rq
        have hmem_Sj : r ∈ S j :=
          Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hr_sdiff_A, by omega⟩))
        exact hr_not_Sj hmem_Sj
      have hcop_q_sigR : q.Coprime (sigma R) := hq_prime.coprime_iff_not_dvd.mpr hq_not_dvd_sigR
      have hcop_qpow_sigR : (q ^ (n.factorization q)).Coprime (sigma R) := hcop_q_sigR.pow_left _
      have hqpow_dvd_2n : q ^ (n.factorization q) ∣ sigma R * sigma (P j) := by
        rw [hsig_split]
        exact dvd_mul_of_dvd_right (Nat.ordProj_dvd n q) 2
      exact (hcop_qpow_sigR.dvd_mul_left).mp hqpow_dvd_2n
    have hsig_Pj_pos : 0 < sigma (P j) := lt_of_lt_of_le hPj_pos (le_sigma_of_pos hPj_pos)
    have hN_le : N ≤ 2 * P j := le_trans (Nat.le_of_dvd hsig_Pj_pos hN_dvd) hsig_Pj_le
    calc 2 * P (j + 1) = 2 * (P j * N) := by rw [hP_succ]
      _ ≤ 2 * (P j * (2 * P j)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (P j) hN_le)
      _ = (2 * P j) ^ 2 := by ring
  have hind : ∀ j, 2 * P j ≤ (2 * M) ^ (2 ^ j) := by
    intro j
    induction j with
    | zero =>
      rw [hP_zero]
      simp
    | succ j ih =>
      calc 2 * P (j + 1) ≤ (2 * P j) ^ 2 := hstep j
        _ = (2 * P j) * (2 * P j) := by ring
        _ ≤ (2 * M) ^ (2 ^ j) * (2 * M) ^ (2 ^ j) := Nat.mul_le_mul ih ih
        _ = (2 * M) ^ (2 ^ (j + 1)) := by
          rw [← pow_add]
          congr 1
          rw [pow_succ]
          ring
  have hpart1 : 2 * n ≤ (2 * M) ^ (2 ^ h) := by
    rw [← hP_h]
    exact hind h
  have hA5 : ∀ p ∈ A, 5 ≤ p ∧ p.Prime := fun p hp => mem_primeFactors_ge_five hodd hnot3 (hAsub hp)
  have hbaseQ := Conjectures.OddPerfect.RoughStartRadicalPrefix A hne hA5 hleQ hgtQ
  have hradQ : (∏ p ∈ A, (p : ℚ)) ≤ (8 / 5 : ℚ) ^ (2 ^ A.card) := by
    by_cases h5 : 5 ∈ A
    · simp only [if_pos h5] at hbaseQ
      have hsub_nonneg : (0 : ℚ) ≤ (8 / 5 : ℚ) ^ (2 ^ (A.card - 1)) := by positivity
      linarith
    · simp only [if_neg h5] at hbaseQ
      have hsub_nonneg : (0 : ℚ) ≤ (3 / 2 : ℚ) ^ (2 ^ (A.card - 1)) := by positivity
      have h32_le : (3 / 2 : ℚ) ^ (2 ^ A.card) ≤ (8 / 5 : ℚ) ^ (2 ^ A.card) :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
      linarith
  have hradR0 : (∏ p ∈ A, (p : ℝ)) ≤ (8 / 5 : ℝ) ^ (2 ^ A.card) := by
    have hcast : ((∏ p ∈ A, (p : ℚ) : ℚ) : ℝ) ≤ (((8 / 5 : ℚ) ^ (2 ^ A.card) : ℚ) : ℝ) := by
      exact_mod_cast hradQ
    simpa only [Rat.cast_prod, Rat.cast_natCast, Rat.cast_pow, Rat.cast_div,
      Rat.cast_ofNat] using hcast
  have hpow_le : 2 ^ A.card ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hcard
  have hradR : (∏ p ∈ A, (p : ℝ)) ≤ (8 / 5 : ℝ) ^ (2 ^ k) :=
    hradR0.trans (pow_le_pow_right₀ (by norm_num) hpow_le)
  have hM_le_nat : M ≤ (∏ p ∈ A, p) ^ E :=
    prod_pow_le_prod_pow_const A (fun p => n.factorization p) E
      (fun p hp => (hA5 p hp).2.pos) hexp
  have hM_le_R : (M : ℝ) ≤ (∏ p ∈ A, (p : ℝ)) ^ E := by
    have h1 : (M : ℝ) ≤ (((∏ p ∈ A, p) ^ E : ℕ) : ℝ) := by exact_mod_cast hM_le_nat
    simpa only [Nat.cast_pow, Nat.cast_prod] using h1
  have hprod_nonneg : (0 : ℝ) ≤ ∏ p ∈ A, (p : ℝ) :=
    Finset.prod_nonneg (fun p _ => Nat.cast_nonneg p)
  have hpart2 : (M : ℝ) ≤ (8 / 5 : ℝ) ^ (E * 2 ^ k) := by
    calc (M : ℝ) ≤ (∏ p ∈ A, (p : ℝ)) ^ E := hM_le_R
      _ ≤ ((8 / 5 : ℝ) ^ (2 ^ k)) ^ E := pow_le_pow_left₀ hprod_nonneg hradR E
      _ = (8 / 5 : ℝ) ^ (E * 2 ^ k) := by rw [← pow_mul, mul_comm]
  exact ⟨hpart1, hpart2⟩
