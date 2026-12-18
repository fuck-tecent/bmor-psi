import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Order.Interval.Finset.Nat

private lemma factorization_prod_Icc {n : ℕ} (hn : 1 ≤ n) :
    (∏ m ∈ Finset.Icc 2 n, m ^ (n.factorization m)) = n := by
  have hn0 : n ≠ 0 := by omega
  have hsub : n.factorization.support ⊆ Finset.Icc 2 n := by
    intro p hp
    have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactors (by simpa only [Nat.support_factorization] using hp)
    have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors (by simpa only [Nat.support_factorization] using hp)
    exact Finset.mem_Icc.2 ⟨hprime.two_le, Nat.le_of_dvd (by omega) hdvd⟩
  have hprod : (∏ m ∈ Finset.Icc 2 n, m ^ (n.factorization m)) =
      ∏ m ∈ n.factorization.support, m ^ (n.factorization m) := by
    refine (Finset.prod_subset hsub ?_).symm
    intro m _ hm
    have h0 : n.factorization m = 0 := by
      simpa only [Finsupp.mem_support_iff, not_not] using hm
    rw [h0, pow_zero]
  rw [hprod]
  exact Nat.prod_factorization_pow_eq_self hn0

private lemma factorization_outside_Icc {n m : ℕ} (hn : 1 ≤ n) (hm : m ∉ Finset.Icc 2 n) :
    n.factorization m = 0 := by
  by_contra hne
  have hmem : m ∈ n.primeFactors := by
    rw [← Nat.support_factorization]
    exact Finsupp.mem_support_iff.2 hne
  have hprime : Nat.Prime m := Nat.prime_of_mem_primeFactors hmem
  have hdvd : m ∣ n := Nat.dvd_of_mem_primeFactors hmem
  exact hm (Finset.mem_Icc.2 ⟨hprime.two_le, Nat.le_of_dvd (by omega) hdvd⟩)

private lemma prime_of_factorization_pos {n m : ℕ} (h : 0 < n.factorization m) : Nat.Prime m := by
  have hmem : m ∈ n.primeFactors := by
    rw [← Nat.support_factorization]
    exact Finsupp.mem_support_iff.2 (Nat.ne_of_gt h)
  exact Nat.prime_of_mem_primeFactors hmem

private lemma finsupp_finset_sum_apply {ι : Type*} (s : Finset ι) (f : ι → ℕ →₀ ℕ) (k : ℕ) :
    (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp only [Finset.sum_empty, Finsupp.coe_zero, Pi.zero_apply]
  · intro a t ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]

private lemma prod_Icc_prime_pow_eq_factorization {n : ℕ} {g : ℕ → ℕ}
    (hg_out : ∀ m, m ∉ Finset.Icc 2 n → g m = 0)
    (hg_prime : ∀ m, 0 < g m → Nat.Prime m)
    (hg_prod : (∏ m ∈ Finset.Icc 2 n, m ^ (g m)) = n) :
    g = fun m => n.factorization m := by
  have hterm_ne : ∀ m ∈ Finset.Icc 2 n, m ^ (g m) ≠ 0 := by
    intro m hm
    have hm2 : 2 ≤ m := (Finset.mem_Icc.1 hm).1
    exact pow_ne_zero (g m) (by omega)
  funext k
  have hfact : n.factorization k =
      ∑ m ∈ Finset.Icc 2 n, g m * m.factorization k := by
    have h1 : (∏ m ∈ Finset.Icc 2 n, m ^ (g m)).factorization k =
        ∑ m ∈ Finset.Icc 2 n, g m * m.factorization k := by
      rw [Nat.factorization_prod hterm_ne, finsupp_finset_sum_apply]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    rwa [hg_prod] at h1
  rw [hfact]
  by_cases hk : k ∈ Finset.Icc 2 n
  · rw [Finset.sum_eq_single k]
    · by_cases hgk : g k = 0
      · simp only [hgk, zero_mul]
      · have hp : Nat.Prime k := hg_prime k (Nat.pos_of_ne_zero hgk)
        rw [hp.factorization_self, mul_one]
    · intro m _ hmk
      by_cases hgm : g m = 0
      · simp only [hgm, zero_mul]
      · have hp : Nat.Prime m := hg_prime m (Nat.pos_of_ne_zero hgm)
        rw [hp.factorization, Finsupp.single_eq_of_ne hmk.symm, mul_zero]
    · intro hnot
      exact (hnot hk).elim
  · rw [hg_out k hk]
    symm
    refine Finset.sum_eq_zero fun m hm => ?_
    by_cases hgm : g m = 0
    · simp only [hgm, zero_mul]
    · have hp : Nat.Prime m := hg_prime m (Nat.pos_of_ne_zero hgm)
      have hmk : m ≠ k := fun heq => hk (heq ▸ hm)
      rw [hp.factorization, Finsupp.single_eq_of_ne hmk.symm, mul_zero]

theorem Conjectures.TriangleLogSaving.P012V2 : (∀ (S : Set ℕ),
  (∀ m ∈ S, 2 ≤ m) →
  ((∀ n : ℕ, 1 ≤ n →
    ∃! f : ℕ → ℕ,
      (∀ m, m ∉ Finset.Icc 2 n → f m = 0) ∧
      (∀ m, 0 < f m → m ∈ S) ∧
      (∏ m ∈ Finset.Icc 2 n, m ^ (f m)) = n) ↔
  S = {p : ℕ | Nat.Prime p})) := by
  intro S hS2
  constructor
  · intro hU
    have hprime_sub : ∀ p : ℕ, Nat.Prime p → p ∈ S := by
      intro p hp
      obtain ⟨f, ⟨_, hfS, hfprod⟩, _⟩ := hU p hp.one_le
      have hex : ∃ m ∈ Finset.Icc 2 p, 0 < f m := by
        by_contra hall
        push Not at hall
        have hprod1 : (∏ m ∈ Finset.Icc 2 p, m ^ (f m)) = 1 := by
          refine Finset.prod_eq_one fun m hm => ?_
          have h0 : f m = 0 := Nat.eq_zero_of_le_zero (hall m hm)
          rw [h0, pow_zero]
        rw [hprod1] at hfprod
        exact hp.ne_one hfprod.symm
      rcases hex with ⟨m, hmIcc, hmpos⟩
      have hm_dvd_pow : m ∣ m ^ (f m) := dvd_pow_self m (Nat.ne_of_gt hmpos)
      have hpow_dvd : m ^ (f m) ∣ ∏ k ∈ Finset.Icc 2 p, k ^ (f k) :=
        Finset.dvd_prod_of_mem (fun k => k ^ (f k)) hmIcc
      have hm_dvd_p : m ∣ p := dvd_trans hm_dvd_pow (hfprod ▸ hpow_dvd)
      have hm2 : 2 ≤ m := (Finset.mem_Icc.1 hmIcc).1
      rcases hp.eq_one_or_self_of_dvd m hm_dvd_p with hm1 | hmp
      · omega
      · rw [← hmp]
        exact hfS m hmpos
    ext s
    constructor
    · intro hs
      have hs2 : 2 ≤ s := hS2 s hs
      have hs1 : 1 ≤ s := by omega
      obtain ⟨f, _, huniq⟩ := hU s hs1
      have hfact_ok :
          (∀ m, m ∉ Finset.Icc 2 s → s.factorization m = 0) ∧
          (∀ m, 0 < s.factorization m → m ∈ S) ∧
          (∏ m ∈ Finset.Icc 2 s, m ^ (s.factorization m)) = s :=
        ⟨fun m hm => factorization_outside_Icc hs1 hm,
         fun m hm => hprime_sub m (prime_of_factorization_pos hm),
         factorization_prod_Icc hs1⟩
      let g : ℕ → ℕ := fun m => if m = s then 1 else 0
      have hg_ok :
          (∀ m, m ∉ Finset.Icc 2 s → g m = 0) ∧
          (∀ m, 0 < g m → m ∈ S) ∧
          (∏ m ∈ Finset.Icc 2 s, m ^ (g m)) = s := by
        refine ⟨?_, ?_, ?_⟩
        · intro m hm
          have hms : m ≠ s := fun heq => hm (heq.symm ▸ Finset.mem_Icc.2 ⟨hs2, le_rfl⟩)
          simp only [g, hms, ↓reduceIte]
        · intro m hm
          by_cases hms : m = s
          · exact hms ▸ hs
          · simp only [g, hms, ↓reduceIte] at hm
            omega
        · rw [Finset.prod_eq_single s]
          · simp only [g, ↓reduceIte, pow_one]
          · intro m _ hms
            simp only [g, hms, ↓reduceIte, pow_zero]
          · intro hnot
            exact (hnot (Finset.mem_Icc.2 ⟨hs2, le_rfl⟩)).elim
      have heq : (fun m => s.factorization m) = g :=
        (huniq _ hfact_ok).trans (huniq _ hg_ok).symm
      have hs_fact : s.factorization s = 1 := by
        have h := congrFun heq s
        simp only [g, ↓reduceIte] at h
        exact h
      exact prime_of_factorization_pos (by rw [hs_fact]; exact Nat.zero_lt_one)
    · intro hs
      exact hprime_sub s hs
  · rintro rfl n hn
    refine ⟨fun m => n.factorization m,
      ⟨fun m hm => factorization_outside_Icc hn hm,
       fun m hm => prime_of_factorization_pos hm,
       factorization_prod_Icc hn⟩,
      ?_⟩
    intro g ⟨hg_out, hg_prime, hg_prod⟩
    exact prod_Icc_prime_pow_eq_factorization hg_out hg_prime hg_prod
