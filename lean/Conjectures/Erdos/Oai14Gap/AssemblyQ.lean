import Conjectures.Erdos.Oai14Gap.BridgeQ

/-
SPDX-License-Identifier: Apache-2.0
Assembly of the effective gap bound for powerful arithmetic progressions
from the coprime quadratic inequality desiredQ_all.
-/

namespace Oai14Gap
open Real BealWork.Triples Oai14Neighbors
open scoped BigOperators
noncomputable section

section AssemblyQSection

private lemma sq_sub_sq_eq_mul {N D : ℕ} (hlt : D < N) :
    N ^ 2 - D ^ 2 = (N - D) * (N + D) := by
  have h : (N - D) * (N + D) + D ^ 2 = N ^ 2 := by
    zify [hlt.le]
    ring
  omega

private lemma mem_simple_iff' {m p : ℕ} (hm : m ≠ 0) :
    p ∈ m.primeFactors.filter (fun q => m.factorization q = 1) ↔
      p.Prime ∧ m.factorization p = 1 := by
  simp only [Finset.mem_filter, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨hp, -, -⟩, hf⟩
    exact ⟨hp, hf⟩
  · rintro ⟨hp, hf⟩
    refine ⟨⟨hp, ?_, hm⟩, hf⟩
    exact (hp.dvd_iff_one_le_factorization hm).mpr (by omega)

private lemma odd_prime_not_both_Q {N D p : ℕ} (hlt : D < N) (hcop : Nat.Coprime N D)
    (hp : p.Prime) (hp2 : p ≠ 2) (h1 : p ∣ N - D) (h2 : p ∣ N + D) : False := by
  have hsum : p ∣ (N + D) + (N - D) := Nat.dvd_add h2 h1
  have hdiff : p ∣ (N + D) - (N - D) := Nat.dvd_sub h2 h1
  have heq1 : (N + D) + (N - D) = 2 * N := by omega
  have heq2 : (N + D) - (N - D) = 2 * D := by omega
  rw [heq1] at hsum
  rw [heq2] at hdiff
  have hnd2 : ¬ p ∣ 2 := fun h => by
    have hle := Nat.le_of_dvd (by decide : 0 < 2) h
    have hge := hp.two_le
    omega
  have hpN : p ∣ N := (hp.dvd_mul.mp hsum).resolve_left hnd2
  have hpD : p ∣ D := (hp.dvd_mul.mp hdiff).resolve_left hnd2
  exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpN hpD)

private lemma two_factorization_both_odd {N D : ℕ} (hlt : D < N)
    (hN : ¬ 2 ∣ N) (hD : ¬ 2 ∣ D) :
    ((N - D).factorization 2 = 1 ∧ 2 ≤ (N + D).factorization 2) ∨
      (2 ≤ (N - D).factorization 2 ∧ (N + D).factorization 2 = 1) := by
  obtain ⟨a, ha⟩ : ∃ a, N = 2 * a + 1 := ⟨N / 2, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, D = 2 * b + 1 := ⟨D / 2, by omega⟩
  have hm_eq : N - D = 2 * (a - b) := by omega
  have hp_eq : N + D = 2 * (a + b + 1) := by omega
  have hab_ne : a - b ≠ 0 := by omega
  rw [hm_eq, hp_eq, Nat.factorization_mul (by decide) hab_ne,
    Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply, Finsupp.add_apply,
    Nat.prime_two.factorization_self]
  rcases Nat.even_or_odd (a - b) with ⟨m, hm⟩ | ⟨m, hm⟩
  · right
    have h2m : 1 ≤ (a - b).factorization 2 :=
      Nat.prime_two.factorization_pos_of_dvd hab_ne ⟨m, by omega⟩
    have hnd : ¬ 2 ∣ (a + b + 1) := by omega
    rw [Nat.factorization_eq_zero_of_not_dvd hnd]
    omega
  · left
    have hnd : ¬ 2 ∣ (a - b) := by omega
    have h2p : 1 ≤ (a + b + 1).factorization 2 :=
      Nat.prime_two.factorization_pos_of_dvd (by omega) ⟨m + b + 1, by omega⟩
    rw [Nat.factorization_eq_zero_of_not_dvd hnd]
    omega

private lemma simplePart_Q_even {N D : ℕ} (hlt : D < N) (hcop : Nat.Coprime N D)
    (h2 : 2 ∣ D ∨ 2 ∣ N) :
    simplePart (N - D) * simplePart (N + D) = simplePart (N ^ 2 - D ^ 2) := by
  have hm1 : N - D ≠ 0 := by omega
  have hp1 : N + D ≠ 0 := by omega
  have hprod : N ^ 2 - D ^ 2 = (N - D) * (N + D) := sq_sub_sq_eq_mul hlt
  have hsq_ne : N ^ 2 - D ^ 2 ≠ 0 := by rw [hprod]; exact Nat.mul_ne_zero hm1 hp1
  let S1 := (N - D).primeFactors.filter (fun p => (N - D).factorization p = 1)
  let S2 := (N + D).primeFactors.filter (fun p => (N + D).factorization p = 1)
  let S := (N ^ 2 - D ^ 2).primeFactors.filter (fun p => (N ^ 2 - D ^ 2).factorization p = 1)
  have hcop' : Nat.Coprime (N - D) (N + D) := by
    refine Nat.coprime_of_dvd fun p hp h1 h2' => ?_
    by_cases hp2 : p = 2
    · subst p
      rcases h2 with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hN2 : 2 ∣ N := by obtain ⟨m, hm⟩ := h2'; exact ⟨m - k, by omega⟩
        exact Nat.prime_two.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hN2 ⟨k, rfl⟩)
      · have hD2 : 2 ∣ D := by obtain ⟨m, hm⟩ := h2'; exact ⟨m - k, by omega⟩
        exact Nat.prime_two.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd ⟨k, rfl⟩ hD2)
    · exact odd_prime_not_both_Q hlt hcop hp hp2 h1 h2'
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro p hp1' hp2'
    rw [mem_simple_iff' hm1] at hp1'
    rw [mem_simple_iff' hp1] at hp2'
    have d1 : p ∣ N - D := (hp1'.1.dvd_iff_one_le_factorization hm1).mpr (by omega)
    have d2 : p ∣ N + D := (hp2'.1.dvd_iff_one_le_factorization hp1).mpr (by omega)
    exact hp1'.1.not_dvd_one (hcop'.gcd_eq_one ▸ Nat.dvd_gcd d1 d2)
  have hunion : S1 ∪ S2 = S := by
    ext p
    simp only [Finset.mem_union, S1, S2, S, mem_simple_iff' hm1, mem_simple_iff' hp1,
      mem_simple_iff' hsq_ne]
    rw [hprod, Nat.factorization_mul hm1 hp1, Finsupp.add_apply]
    constructor
    · rintro (⟨hp, hf⟩ | ⟨hp, hf⟩)
      · refine ⟨hp, ?_⟩
        have d1 : p ∣ N - D := (hp.dvd_iff_one_le_factorization hm1).mpr (by omega)
        have nd2 : ¬ p ∣ N + D := fun d2 =>
          hp.not_dvd_one (hcop'.gcd_eq_one ▸ Nat.dvd_gcd d1 d2)
        rw [Nat.factorization_eq_zero_of_not_dvd nd2, hf]
      · refine ⟨hp, ?_⟩
        have d2 : p ∣ N + D := (hp.dvd_iff_one_le_factorization hp1).mpr (by omega)
        have nd1 : ¬ p ∣ N - D := fun d1 =>
          hp.not_dvd_one (hcop'.gcd_eq_one ▸ Nat.dvd_gcd d1 d2)
        rw [Nat.factorization_eq_zero_of_not_dvd nd1, hf]
    · rintro ⟨hp, hf⟩
      have hcases : ((N - D).factorization p = 1 ∧ (N + D).factorization p = 0) ∨
          ((N - D).factorization p = 0 ∧ (N + D).factorization p = 1) := by omega
      rcases hcases with ⟨h1, _⟩ | ⟨_, h2'⟩
      · exact Or.inl ⟨hp, h1⟩
      · exact Or.inr ⟨hp, h2'⟩
  unfold simplePart
  rw [← Finset.prod_union hdisj, hunion]

private lemma simplePart_Q_odd {N D : ℕ} (hlt : D < N) (hcop : Nat.Coprime N D)
    (hN : ¬ 2 ∣ N) (hD : ¬ 2 ∣ D) :
    simplePart (N - D) * simplePart (N + D) = 2 * simplePart (N ^ 2 - D ^ 2) := by
  have hm1 : N - D ≠ 0 := by omega
  have hp1 : N + D ≠ 0 := by omega
  have hprod : N ^ 2 - D ^ 2 = (N - D) * (N + D) := sq_sub_sq_eq_mul hlt
  have hsq_ne : N ^ 2 - D ^ 2 ≠ 0 := by rw [hprod]; exact Nat.mul_ne_zero hm1 hp1
  let S1 := (N - D).primeFactors.filter (fun p => (N - D).factorization p = 1)
  let S2 := (N + D).primeFactors.filter (fun p => (N + D).factorization p = 1)
  let S := (N ^ 2 - D ^ 2).primeFactors.filter (fun p => (N ^ 2 - D ^ 2).factorization p = 1)
  have h2_cases := two_factorization_both_odd hlt hN hD
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro p hp1' hp2'
    rw [mem_simple_iff' hm1] at hp1'
    rw [mem_simple_iff' hp1] at hp2'
    by_cases hp2 : p = 2
    · subst p
      rcases h2_cases with ⟨_, hge⟩ | ⟨hge, _⟩ <;> omega
    · have d1 : p ∣ N - D := (hp1'.1.dvd_iff_one_le_factorization hm1).mpr (by omega)
      have d2 : p ∣ N + D := (hp2'.1.dvd_iff_one_le_factorization hp1).mpr (by omega)
      exact odd_prime_not_both_Q hlt hcop hp1'.1 hp2 d1 d2
  have h2_not_S : 2 ∉ S := by
    rw [show 2 ∈ S ↔ Nat.Prime 2 ∧ (N ^ 2 - D ^ 2).factorization 2 = 1 from mem_simple_iff' hsq_ne]
    rw [hprod, Nat.factorization_mul hm1 hp1, Finsupp.add_apply]
    rintro ⟨_, hf⟩
    rcases h2_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hunion : S1 ∪ S2 = insert 2 S := by
    ext p
    simp only [Finset.mem_union, Finset.mem_insert, S1, S2, S, mem_simple_iff' hm1,
      mem_simple_iff' hp1, mem_simple_iff' hsq_ne]
    rw [hprod, Nat.factorization_mul hm1 hp1, Finsupp.add_apply]
    by_cases hp2 : p = 2
    · subst p
      constructor
      · intro _; exact Or.inl rfl
      · intro _
        rcases h2_cases with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact Or.inl ⟨Nat.prime_two, h1⟩
        · exact Or.inr ⟨Nat.prime_two, h2⟩
    · simp only [hp2, false_or]
      constructor
      · rintro (⟨hp, hf⟩ | ⟨hp, hf⟩)
        · refine ⟨hp, ?_⟩
          have d1 : p ∣ N - D := (hp.dvd_iff_one_le_factorization hm1).mpr (by omega)
          have nd2 : ¬ p ∣ N + D := fun d2 => odd_prime_not_both_Q hlt hcop hp hp2 d1 d2
          rw [Nat.factorization_eq_zero_of_not_dvd nd2, hf]
        · refine ⟨hp, ?_⟩
          have d2 : p ∣ N + D := (hp.dvd_iff_one_le_factorization hp1).mpr (by omega)
          have nd1 : ¬ p ∣ N - D := fun d1 => odd_prime_not_both_Q hlt hcop hp hp2 d1 d2
          rw [Nat.factorization_eq_zero_of_not_dvd nd1, hf]
      · rintro ⟨hp, hf⟩
        have hcases : ((N - D).factorization p = 1 ∧ (N + D).factorization p = 0) ∨
            ((N - D).factorization p = 0 ∧ (N + D).factorization p = 1) := by omega
        rcases hcases with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact Or.inl ⟨hp, h1⟩
        · exact Or.inr ⟨hp, h2⟩
  unfold simplePart
  rw [← Finset.prod_union hdisj, hunion, Finset.prod_insert h2_not_S]

private lemma log_reduced_even_or_D {N D : ℕ} (hD : 0 < D) (hlt : D < N)
    (hcop : Nat.Coprime N D) (h2 : 2 ∣ D ∨ 2 ∣ N) :
    (5 / 3 - √(5 / 2)) * log N <
      log 648 + (5 / 3) * log D +
        log ((simplePart (N - D) * simplePart N * simplePart (N + D) : ℕ) : ℝ) := by
  have hdes := desiredQ_all hD hlt hcop
  unfold DesiredQ at hdes
  have hc : constQ N D ≤ 13.42 := by
    unfold constQ
    rcases h2 with hd | hn
    · rw [ite_eq_left hd]; norm_num
    · by_cases hd : 2 ∣ D
      · rw [ite_eq_left hd]; norm_num
      · rw [ite_eq_right hd, ite_eq_left hn]
  have hR := RStar_pos
  have hdiv : (2 * AStar / RStar) * log N <
      2 * constQ N D / RStar + (2 * YStar / RStar) * log (simplePart N) +
        log (simplePart (N ^ 2 - D ^ 2)) + (5 / 3) * log D := by
    have hmul := mul_lt_mul_of_pos_left hdes (show 0 < 2 / RStar by positivity)
    have h1 : 2 / RStar * (AStar * log N) = (2 * AStar / RStar) * log N := by ring
    have h2' : 2 / RStar * (constQ N D + YStar * log (simplePart N) +
        RStar / 2 * log (simplePart (N ^ 2 - D ^ 2)) + (5 * RStar / 6) * log D) =
        2 * constQ N D / RStar + (2 * YStar / RStar) * log (simplePart N) +
        log (simplePart (N ^ 2 - D ^ 2)) + (5 / 3) * log D := by
      field_simp
      ring
    linarith
  rw [two_AStar_div_RStar] at hdiv
  have hYR : 2 * YStar / RStar ≤ 1 := by
    rw [div_le_one hR]
    linarith [YStar_bounds.2, RStar_bounds.1]
  have hP1 : (2 * YStar / RStar) * log (simplePart N) ≤ log (simplePart N) := by
    have hnn := log_natCast_nonneg (simplePart N)
    nlinarith
  have h648 : 2 * constQ N D / RStar < log (648 : ℝ) := by
    have hl : log (648 : ℝ) = 3 * log 2 + 4 * log 3 := by
      rw [show (648 : ℝ) = (2 : ℝ) ^ 3 * (3 : ℝ) ^ 4 by norm_num,
        log_mul (by positivity) (by positivity), log_pow, log_pow]
      norm_num
    rw [hl, div_lt_iff₀ hR]
    nlinarith [RStar_bounds.1, log_two_gt_d9, log_three_gt_d9, hc]
  have hmul : simplePart (N - D) * simplePart N * simplePart (N + D) =
      simplePart N * simplePart (N ^ 2 - D ^ 2) := by
    rw [show simplePart (N - D) * simplePart N * simplePart (N + D) =
        simplePart N * (simplePart (N - D) * simplePart (N + D)) by ring,
      simplePart_Q_even hlt hcop h2]
  rw [hmul, Nat.cast_mul, log_mul (by exact_mod_cast (simplePart_pos N).ne')
    (by exact_mod_cast (simplePart_pos (N ^ 2 - D ^ 2)).ne')]
  linarith

private lemma log_reduced_odd {N D : ℕ} (hD : 0 < D) (hlt : D < N)
    (hcop : Nat.Coprime N D) (hN : ¬ 2 ∣ N) (hD2 : ¬ 2 ∣ D) :
    (5 / 3 - √(5 / 2)) * log N <
      log 1024 + (5 / 3) * log D +
        log ((simplePart (N - D) * simplePart N * simplePart (N + D) : ℕ) : ℝ) := by
  have hdes := desiredQ_all hD hlt hcop
  unfold DesiredQ constQ at hdes
  rw [ite_eq_right hD2, ite_eq_right hN] at hdes
  have hR := RStar_pos
  have hdiv : (2 * AStar / RStar) * log N <
      2 * 15.95 / RStar + (2 * YStar / RStar) * log (simplePart N) +
        log (simplePart (N ^ 2 - D ^ 2)) + (5 / 3) * log D := by
    have hmul := mul_lt_mul_of_pos_left hdes (show 0 < 2 / RStar by positivity)
    have h1 : 2 / RStar * (AStar * log N) = (2 * AStar / RStar) * log N := by ring
    have h2' : 2 / RStar * (15.95 + YStar * log (simplePart N) +
        RStar / 2 * log (simplePart (N ^ 2 - D ^ 2)) + (5 * RStar / 6) * log D) =
        2 * 15.95 / RStar + (2 * YStar / RStar) * log (simplePart N) +
        log (simplePart (N ^ 2 - D ^ 2)) + (5 / 3) * log D := by
      field_simp
      ring
    linarith
  rw [two_AStar_div_RStar] at hdiv
  have hYR : 2 * YStar / RStar ≤ 1 := by
    rw [div_le_one hR]
    linarith [YStar_bounds.2, RStar_bounds.1]
  have hP1 : (2 * YStar / RStar) * log (simplePart N) ≤ log (simplePart N) := by
    have hnn := log_natCast_nonneg (simplePart N)
    nlinarith
  have h2048 : 2 * 15.95 / RStar < log (2048 : ℝ) := by
    have hl : log (2048 : ℝ) = 11 * log 2 := by
      rw [show (2048 : ℝ) = (2 : ℝ) ^ 11 by norm_num, log_pow]
      norm_num
    rw [hl, div_lt_iff₀ hR]
    nlinarith [RStar_bounds.1, log_two_gt_d9]
  have hmul : simplePart (N - D) * simplePart N * simplePart (N + D) =
      2 * (simplePart N * simplePart (N ^ 2 - D ^ 2)) := by
    rw [show simplePart (N - D) * simplePart N * simplePart (N + D) =
        simplePart N * (simplePart (N - D) * simplePart (N + D)) by ring,
      simplePart_Q_odd hlt hcop hN hD2]
    ring
  have hlogU : log ((simplePart (N - D) * simplePart N * simplePart (N + D) : ℕ) : ℝ) =
      log 2 + log (simplePart N) + log (simplePart (N ^ 2 - D ^ 2)) := by
    rw [hmul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
      log_mul (by norm_num) (mul_ne_zero (by exact_mod_cast (simplePart_pos N).ne')
        (by exact_mod_cast (simplePart_pos (N ^ 2 - D ^ 2)).ne')),
      log_mul (by exact_mod_cast (simplePart_pos N).ne')
        (by exact_mod_cast (simplePart_pos (N ^ 2 - D ^ 2)).ne')]
    ring
  have hlog2048 : log (2048 : ℝ) = log 2 + log 1024 := by
    rw [show (2048 : ℝ) = 2 * 1024 by norm_num, log_mul (by norm_num) (by norm_num)]
  linarith

private lemma three_fifths_exp :
    (3 / 5 : ℝ) * (5 / 3 - √(5 / 2)) = 1 - 3 / √10 := by
  have h1 : (3 / 5 : ℝ) * √(5 / 2) = 3 / √10 := by
    have hpos1 : 0 ≤ (3 / 5 : ℝ) * √(5 / 2) := by positivity
    have hpos2 : 0 ≤ (3 : ℝ) / √10 := by positivity
    rw [← Real.sqrt_sq hpos1, ← Real.sqrt_sq hpos2]
    congr 1
    rw [mul_pow, div_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  linarith

private lemma exp_lt_one_tenth : 1 - 3 / √10 < (1 : ℝ) / 10 := by
  have hsq : (0 : ℝ) < √10 := Real.sqrt_pos.mpr (by norm_num)
  have hsq_sq : (√10) ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hlt : √10 < 10 / 3 := by nlinarith
  have h9 : (9 : ℝ) / 10 < 3 / √10 := by
    rw [lt_div_iff₀ hsq]
    linarith
  linarith

private lemma log_648_lt_log_52 : (3 / 5 : ℝ) * log 648 < log 52 := by
  have h : log ((648 : ℝ) ^ 3) < log ((52 : ℝ) ^ 5) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  norm_num at h
  linarith

private lemma log_256_lt_log_52 : (3 / 5 : ℝ) * log 256 < log 52 := by
  have h : log ((256 : ℝ) ^ 3) < log ((52 : ℝ) ^ 5) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  norm_num at h
  linarith

private lemma powerful_gcd {n d : ℕ} (hd : 0 < d) (hlt : d < n)
    (hn : ∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ n)
    (hnp : ∀ p : ℕ, p.Prime → p ∣ n + d → p ^ 2 ∣ n + d) :
    ∀ p : ℕ, p.Prime → p ∣ Nat.gcd n d → p ^ 2 ∣ Nat.gcd n d := by
  set g := Nat.gcd n d
  have hg : 0 < g := Nat.gcd_pos_of_pos_right n hd
  have hg0 : g ≠ 0 := hg.ne'
  set N := n / g
  set D := d / g
  have hn_eq : n = g * N := (Nat.mul_div_cancel' (Nat.gcd_dvd_left n d)).symm
  have hd_eq : d = g * D := (Nat.mul_div_cancel' (Nat.gcd_dvd_right n d)).symm
  have hcop : Nat.Coprime N D := Nat.coprime_div_gcd_div_gcd hg
  have hN0 : N ≠ 0 := by
    intro h; rw [h, mul_zero] at hn_eq; omega
  have hND0 : N + D ≠ 0 := (Nat.add_pos_left (Nat.pos_of_ne_zero hN0) D).ne'
  intro p hp hpg
  rw [hp.pow_dvd_iff_le_factorization hg0]
  by_cases hpN : p ∣ N
  · have hndD : ¬ p ∣ D := fun hpD =>
      hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpN hpD)
    have hndND : ¬ p ∣ N + D := fun hpND => by
      have : p ∣ (N + D) - N := Nat.dvd_sub hpND hpN
      rw [Nat.add_sub_cancel_left] at this
      exact hndD this
    have hadd_eq : n + d = g * (N + D) := by rw [hn_eq, hd_eq, ← mul_add]
    have hpow := hnp p hp (hadd_eq ▸ dvd_mul_of_dvd_left hpg (N + D))
    have hge : 2 ≤ (n + d).factorization p :=
      (hp.pow_dvd_iff_le_factorization (by omega)).mp hpow
    rw [hadd_eq, Nat.factorization_mul hg0 hND0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hndND, add_zero] at hge
    exact hge
  · have hpow := hn p hp (hn_eq ▸ dvd_mul_of_dvd_left hpg N)
    have hge : 2 ≤ n.factorization p :=
      (hp.pow_dvd_iff_le_factorization (by omega)).mp hpow
    rw [hn_eq, Nat.factorization_mul hg0 hN0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpN, add_zero] at hge
    exact hge

private lemma simple_mem_gcd {g m p : ℕ} (hg0 : g ≠ 0) (hm0 : m ≠ 0)
    (hpow : ∀ q : ℕ, q.Prime → q ∣ g * m → q ^ 2 ∣ g * m)
    (hp : p.Prime) (hf : m.factorization p = 1) :
    p ∈ g.primeFactors := by
  have hpm : p ∣ m := (hp.dvd_iff_one_le_factorization hm0).mpr (by omega)
  have hgm0 : g * m ≠ 0 := Nat.mul_ne_zero hg0 hm0
  have h2 : 2 ≤ (g * m).factorization p :=
    (hp.pow_dvd_iff_le_factorization hgm0).mp (hpow p hp (dvd_mul_of_dvd_right hpm g))
  rw [Nat.factorization_mul hg0 hm0, Finsupp.add_apply, hf] at h2
  exact Nat.mem_primeFactors.mpr ⟨hp, (hp.dvd_iff_one_le_factorization hg0).mpr (by omega), hg0⟩

private lemma simple_prod_dvd_rad {n d : ℕ} (hd : 0 < d) (hlt : d < n)
    (hnm : ∀ p : ℕ, p.Prime → p ∣ n - d → p ^ 2 ∣ n - d)
    (hn : ∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ n)
    (hnp : ∀ p : ℕ, p.Prime → p ∣ n + d → p ^ 2 ∣ n + d) :
    simplePart (n / Nat.gcd n d - d / Nat.gcd n d) *
      simplePart (n / Nat.gcd n d) *
      simplePart (n / Nat.gcd n d + d / Nat.gcd n d) ∣
      ∏ p ∈ (Nat.gcd n d).primeFactors, p := by
  set g := Nat.gcd n d
  have hg : 0 < g := Nat.gcd_pos_of_pos_right n hd
  have hg0 : g ≠ 0 := hg.ne'
  set N := n / g
  set D := d / g
  have hn_eq : n = g * N := (Nat.mul_div_cancel' (Nat.gcd_dvd_left n d)).symm
  have hd_eq : d = g * D := (Nat.mul_div_cancel' (Nat.gcd_dvd_right n d)).symm
  have hcop : Nat.Coprime N D := Nat.coprime_div_gcd_div_gcd hg
  have hD_pos : 0 < D := by
    by_contra h; push Not at h
    have hD0 : D = 0 := Nat.eq_zero_of_le_zero h
    rw [hD0, mul_zero] at hd_eq; omega
  have hDN : D < N := by
    by_contra h; push Not at h
    have : n ≤ d := by rw [hn_eq, hd_eq]; exact Nat.mul_le_mul_left g h
    omega
  have hm0 : N - D ≠ 0 := by omega
  have hN0 : N ≠ 0 := by omega
  have hp0 : N + D ≠ 0 := by omega
  have hnm_eq : n - d = g * (N - D) := by rw [hn_eq, hd_eq, Nat.mul_sub]
  have hnp_eq : n + d = g * (N + D) := by rw [hn_eq, hd_eq, ← mul_add]
  let S1 := (N - D).primeFactors.filter (fun p => (N - D).factorization p = 1)
  let S2 := N.primeFactors.filter (fun p => N.factorization p = 1)
  let S3 := (N + D).primeFactors.filter (fun p => (N + D).factorization p = 1)
  have h12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    rw [mem_simple_iff' hm0] at h1
    rw [mem_simple_iff' hN0] at h2
    have d1 : p ∣ N - D := (h1.1.dvd_iff_one_le_factorization hm0).mpr (by omega)
    have d2 : p ∣ N := (h2.1.dvd_iff_one_le_factorization hN0).mpr (by omega)
    have dD : p ∣ D := by
      have : p ∣ N - (N - D) := Nat.dvd_sub d2 d1
      rwa [Nat.sub_sub_self hDN.le] at this
    exact h1.1.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd d2 dD)
  have h23 : Disjoint S2 S3 := by
    rw [Finset.disjoint_left]
    intro p h2 h3
    rw [mem_simple_iff' hN0] at h2
    rw [mem_simple_iff' hp0] at h3
    have d2 : p ∣ N := (h2.1.dvd_iff_one_le_factorization hN0).mpr (by omega)
    have d3 : p ∣ N + D := (h3.1.dvd_iff_one_le_factorization hp0).mpr (by omega)
    have dD : p ∣ D := by
      have : p ∣ (N + D) - N := Nat.dvd_sub d3 d2
      rwa [Nat.add_sub_cancel_left] at this
    exact h2.1.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd d2 dD)
  have h13 : Disjoint S1 S3 := by
    rw [Finset.disjoint_left]
    intro p h1 h3
    rw [mem_simple_iff' hm0] at h1
    rw [mem_simple_iff' hp0] at h3
    have d1 : p ∣ N - D := (h1.1.dvd_iff_one_le_factorization hm0).mpr (by omega)
    have d3 : p ∣ N + D := (h3.1.dvd_iff_one_le_factorization hp0).mpr (by omega)
    by_cases hp2 : p = 2
    · subst p
      by_cases hN2 : 2 ∣ N
      · have hD2 : 2 ∣ D := by
          obtain ⟨a, ha⟩ := hN2
          obtain ⟨b, hb⟩ := d3
          exact ⟨b - a, by omega⟩
        exact Nat.prime_two.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hN2 hD2)
      · by_cases hD2 : 2 ∣ D
        · obtain ⟨a, ha⟩ := hD2
          obtain ⟨b, hb⟩ := d3
          exact hN2 ⟨b - a, by omega⟩
        · rcases two_factorization_both_odd hDN hN2 hD2 with ⟨_, hge⟩ | ⟨hge, _⟩ <;> omega
    · exact odd_prime_not_both_Q hDN hcop h1.1 hp2 d1 d3
  have hsub : S1 ∪ S2 ∪ S3 ⊆ g.primeFactors := by
    intro p hp
    simp only [Finset.mem_union] at hp
    rcases hp with (h1 | h2) | h3
    · rw [mem_simple_iff' hm0] at h1
      exact simple_mem_gcd hg0 hm0 (by simpa only [← hnm_eq] using hnm) h1.1 h1.2
    · rw [mem_simple_iff' hN0] at h2
      exact simple_mem_gcd hg0 hN0 (by simpa only [← hn_eq] using hn) h2.1 h2.2
    · rw [mem_simple_iff' hp0] at h3
      exact simple_mem_gcd hg0 hp0 (by simpa only [← hnp_eq] using hnp) h3.1 h3.2
  have hprod : simplePart (N - D) * simplePart N * simplePart (N + D) =
      ∏ p ∈ S1 ∪ S2 ∪ S3, p := by
    unfold simplePart
    rw [Finset.prod_union (Finset.disjoint_union_left.mpr ⟨h13, h23⟩), Finset.prod_union h12]
  rw [hprod]
  exact Finset.prod_dvd_prod_of_subset _ _ _ hsub

private lemma rad_sq_le_of_powerful {g : ℕ} (hg : 0 < g)
    (hpow : ∀ p : ℕ, p.Prime → p ∣ g → p ^ 2 ∣ g) :
    (∏ p ∈ g.primeFactors, p) ^ 2 ≤ g := by
  have hg0 : g ≠ 0 := hg.ne'
  have hdvd : (∏ p ∈ g.primeFactors, p) ^ 2 ∣ ∏ p ∈ g.primeFactors, p ^ g.factorization p := by
    rw [← Finset.prod_pow]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    have ⟨hpr, hpd, _⟩ := Nat.mem_primeFactors.mp hp
    have h2 : 2 ≤ g.factorization p := (hpr.pow_dvd_iff_le_factorization hg0).mp (hpow p hpr hpd)
    exact Nat.pow_dvd_pow p h2
  rw [← Nat.prod_primeFactors_pow_factorization hg0] at hdvd
  exact Nat.le_of_dvd hg hdvd

theorem gap_bound :
    ∀ n d : ℕ, 0 < d → d < n →
      (∀ p : ℕ, p.Prime → p ∣ n - d → p ^ 2 ∣ n - d) →
      (∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ n) →
      (∀ p : ℕ, p.Prime → p ∣ n + d → p ^ 2 ∣ n + d) →
      (n : ℝ) ^ (1 - 3 / Real.sqrt 10) / 52 < (d : ℝ) := by
  intro n d hd hlt hnm hn hnp
  set g := Nat.gcd n d
  have hg : 0 < g := Nat.gcd_pos_of_pos_right n hd
  set N := n / g
  set D := d / g
  have hn_eq : n = g * N := (Nat.mul_div_cancel' (Nat.gcd_dvd_left n d)).symm
  have hd_eq : d = g * D := (Nat.mul_div_cancel' (Nat.gcd_dvd_right n d)).symm
  have hcop : Nat.Coprime N D := Nat.coprime_div_gcd_div_gcd hg
  have hD_pos : 0 < D := by
    by_contra h; push Not at h
    have hD0 : D = 0 := Nat.eq_zero_of_le_zero h
    rw [hD0, mul_zero] at hd_eq; omega
  have hDN : D < N := by
    by_contra h; push Not at h
    have : n ≤ d := by rw [hn_eq, hd_eq]; exact Nat.mul_le_mul_left g h
    omega
  set U : ℕ := simplePart (N - D) * simplePart N * simplePart (N + D)
  have hU_pos : 0 < U :=
    mul_pos (mul_pos (simplePart_pos (N - D)) (simplePart_pos N)) (simplePart_pos (N + D))
  have hpg := powerful_gcd hd hlt hn hnp
  have hUdvd : U ∣ ∏ p ∈ g.primeFactors, p := simple_prod_dvd_rad hd hlt hnm hn hnp
  have hrad_pos : 0 < ∏ p ∈ g.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hU_le_rad : U ≤ ∏ p ∈ g.primeFactors, p := Nat.le_of_dvd hrad_pos hUdvd
  have hU_sq_le : U ^ 2 ≤ g :=
    le_trans (Nat.pow_le_pow_left hU_le_rad 2) (rad_sq_le_of_powerful hg hpg)
  have hgp : (0 : ℝ) < g := by exact_mod_cast hg
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hDp : (0 : ℝ) < D := by exact_mod_cast hD_pos
  have hnp' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hdp' : (0 : ℝ) < d := by exact_mod_cast hd
  have hUp : (0 : ℝ) < U := by exact_mod_cast hU_pos
  have hlogU : 2 * log (U : ℝ) ≤ log (g : ℝ) := by
    have h1 : log ((U : ℝ) ^ 2) ≤ log (g : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hU_sq_le)
    rw [Real.log_pow] at h1
    norm_num at h1
    exact h1
  have hlogn : log (n : ℝ) = log (g : ℝ) + log (N : ℝ) := by
    rw [hn_eq, Nat.cast_mul, Real.log_mul hgp.ne' hNp.ne']
  have hlogd : log (d : ℝ) = log (g : ℝ) + log (D : ℝ) := by
    rw [hd_eq, Nat.cast_mul, Real.log_mul hgp.ne' hDp.ne']
  have hlogg_nn : 0 ≤ log (g : ℝ) := log_natCast_nonneg g
  have hbeta_lt := exp_lt_one_tenth
  have hlog_goal : (1 - 3 / √10) * log (n : ℝ) < log (52 : ℝ) + log (d : ℝ) := by
    by_cases h2 : 2 ∣ D ∨ 2 ∣ N
    · have hred := log_reduced_even_or_D hD_pos hDN hcop h2
      have hmul := mul_lt_mul_of_pos_left hred (by norm_num : (0 : ℝ) < 3 / 5)
      have h35 : (3 / 5 : ℝ) * ((5 / 3 - √(5 / 2)) * log N) = (1 - 3 / √10) * log N := by
        rw [← mul_assoc, three_fifths_exp]
      rw [h35] at hmul
      have h648 := log_648_lt_log_52
      rw [hlogn, hlogd]
      nlinarith
    · push Not at h2
      have hred := log_reduced_odd hD_pos hDN hcop h2.2 h2.1
      have hmul := mul_lt_mul_of_pos_left hred (by norm_num : (0 : ℝ) < 3 / 5)
      have h35 : (3 / 5 : ℝ) * ((5 / 3 - √(5 / 2)) * log N) = (1 - 3 / √10) * log N := by
        rw [← mul_assoc, three_fifths_exp]
      rw [h35] at hmul
      have h2U : 2 ∣ U := by
        have hodd := simplePart_Q_odd hDN hcop h2.2 h2.1
        have hUeq : U = 2 * (simplePart N * simplePart (N ^ 2 - D ^ 2)) := by
          change simplePart (N - D) * simplePart N * simplePart (N + D) = _
          rw [show simplePart (N - D) * simplePart N * simplePart (N + D) =
              simplePart N * (simplePart (N - D) * simplePart (N + D)) by ring, hodd]
          ring
        exact ⟨simplePart N * simplePart (N ^ 2 - D ^ 2), hUeq⟩
      have h2g : 2 ∣ g := by
        have h2rad : 2 ∣ ∏ p ∈ g.primeFactors, p := dvd_trans h2U hUdvd
        have h2sq : 2 ^ 2 ∣ (∏ p ∈ g.primeFactors, p) ^ 2 := pow_dvd_pow_of_dvd h2rad 2
        have hg_dvd : (∏ p ∈ g.primeFactors, p) ^ 2 ∣
            ∏ p ∈ g.primeFactors, p ^ g.factorization p := by
          rw [← Finset.prod_pow]
          refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
          have ⟨hpr, hpd, _⟩ := Nat.mem_primeFactors.mp hp
          exact Nat.pow_dvd_pow p ((hpr.pow_dvd_iff_le_factorization hg.ne').mp (hpg p hpr hpd))
        rw [← Nat.prod_primeFactors_pow_factorization hg.ne'] at hg_dvd
        exact dvd_trans (by decide : 2 ∣ 2 ^ 2) (dvd_trans h2sq hg_dvd)
      have h4g : 4 ≤ g := Nat.le_of_dvd hg (hpg 2 Nat.prime_two h2g)
      have hlog4 : log (4 : ℝ) ≤ log (g : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast h4g)
      have h1024 : log (1024 : ℝ) - log (4 : ℝ) = log (256 : ℝ) := by
        rw [show (1024 : ℝ) = 4 * 256 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
        ring
      have h256 := log_256_lt_log_52
      rw [hlogn, hlogd]
      nlinarith
  have hexp := Real.exp_lt_exp.mpr hlog_goal
  rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 52), Real.exp_log hdp'] at hexp
  have hrpow : (n : ℝ) ^ (1 - 3 / √10) = Real.exp (log (n : ℝ) * (1 - 3 / √10)) :=
    Real.rpow_def_of_pos hnp' _
  rw [hrpow, mul_comm (log (n : ℝ)), div_lt_iff₀ (by norm_num : (0 : ℝ) < 52)]
  linarith

end AssemblyQSection

end
end Oai14Gap
