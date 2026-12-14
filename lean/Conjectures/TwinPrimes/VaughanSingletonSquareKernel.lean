import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Finset.Interval
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

private lemma totient_ge_four_of_ge_twelve {q : ℕ} (hq : 12 ≤ q) : 4 ≤ q.totient := by
  have hpos : 0 < q.totient := Nat.totient_pos.2 (by omega)
  by_cases hp5 : ∃ r : ℕ, r.Prime ∧ 5 ≤ r ∧ r ∣ q
  · rcases hp5 with ⟨r, hr, hr5, hrdvd⟩
    have hdiv : r.totient ∣ q.totient := Nat.totient_dvd_of_dvd hrdvd
    rw [Nat.totient_prime hr] at hdiv
    have hle : r - 1 ≤ q.totient := Nat.le_of_dvd hpos hdiv
    omega
  · push Not at hp5
    by_cases h8 : 8 ∣ q
    · have hdiv : (8 : ℕ).totient ∣ q.totient := Nat.totient_dvd_of_dvd h8
      have h8t : (8 : ℕ).totient = 4 := by decide
      rw [h8t] at hdiv
      exact Nat.le_of_dvd hpos hdiv
    · by_cases h9 : 9 ∣ q
      · have hdiv : (9 : ℕ).totient ∣ q.totient := Nat.totient_dvd_of_dvd h9
        have h9t : (9 : ℕ).totient = 6 := by decide
        rw [h9t] at hdiv
        have hle := Nat.le_of_dvd hpos hdiv
        omega
      · by_cases h12 : 12 ∣ q
        · have hdiv : (12 : ℕ).totient ∣ q.totient := Nat.totient_dvd_of_dvd h12
          have h12t : (12 : ℕ).totient = 4 := by decide
          rw [h12t] at hdiv
          exact Nat.le_of_dvd hpos hdiv
        · exfalso
          have hq0 : q ≠ 0 := by omega
          have hfac : ∀ p ∈ q.primeFactors, p = 2 ∨ p = 3 := by
            intro p hp
            have hpp := Nat.prime_of_mem_primeFactors hp
            have hpd := Nat.dvd_of_mem_primeFactors hp
            have hlt5 : p < 5 := by
              by_contra hge
              push Not at hge
              exact hp5 p hpp hge hpd
            have h2 := hpp.two_le
            interval_cases p
            · left; rfl
            · right; rfl
            · exfalso; exact absurd hpp (by decide)
          have h2le : q.factorization 2 ≤ 2 := by
            by_contra hgt
            push Not at hgt
            have h3 : 3 ≤ q.factorization 2 := by omega
            have hd : 2 ^ 3 ∣ q :=
              dvd_trans (pow_dvd_pow 2 h3) (Nat.ordProj_dvd q 2)
            exact h8 hd
          have h3le : q.factorization 3 ≤ 1 := by
            by_contra hgt
            push Not at hgt
            have h2 : 2 ≤ q.factorization 3 := by omega
            have hd : 3 ^ 2 ∣ q :=
              dvd_trans (pow_dvd_pow 3 h2) (Nat.ordProj_dvd q 3)
            exact h9 hd
          have hq_eq : q = 2 ^ (q.factorization 2) * 3 ^ (q.factorization 3) := by
            have hprod := Nat.prod_factorization_pow_eq_self hq0
            rw [Finsupp.prod] at hprod
            have hsub : q.factorization.support ⊆ ({2, 3} : Finset ℕ) := by
              intro p hp
              rw [Nat.support_factorization] at hp
              rcases hfac p hp with rfl | rfl <;> simp
            have hzero : ∀ p ∈ ({2, 3} : Finset ℕ), p ∉ q.factorization.support →
                p ^ q.factorization p = 1 := by
              intro p _ hnp
              rw [Finsupp.notMem_support_iff.mp hnp, pow_zero]
            rw [Finset.prod_subset hsub hzero] at hprod
            simp only [Finset.prod_pair (by decide : (2 : ℕ) ≠ 3)] at hprod
            exact hprod.symm
          interval_cases ha : q.factorization 2 <;> interval_cases hb : q.factorization 3
          all_goals
            norm_num at hq_eq
            try omega
            try (subst hq_eq; exact h12 (dvd_refl 12))

private lemma card_mul_Ioc_le (p Q : ℕ) (hp : 0 < p) :
    ((Finset.Ioc Q (2 * Q)).filter (fun q => p ∣ q)).card ≤ Q / p + 1 := by
  let f : ℕ → ℕ := fun k => p * k
  have hsub : (Finset.Ioc Q (2 * Q)).filter (fun q => p ∣ q) ⊆
      (Finset.Ioc (Q / p) ((2 * Q) / p)).image f := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image] at hq ⊢
    rcases hq with ⟨⟨hQ, h2Q⟩, ⟨k, rfl⟩⟩
    refine ⟨k, ⟨?_, ?_⟩, rfl⟩
    · exact (Nat.div_lt_iff_lt_mul hp).2 (by linarith)
    · exact (Nat.le_div_iff_mul_le hp).2 (by linarith)
  calc ((Finset.Ioc Q (2 * Q)).filter (fun q => p ∣ q)).card
      ≤ ((Finset.Ioc (Q / p) ((2 * Q) / p)).image f).card := Finset.card_le_card hsub
    _ ≤ (Finset.Ioc (Q / p) ((2 * Q) / p)).card := Finset.card_image_le
    _ = (2 * Q) / p - Q / p := Nat.card_Ioc (Q / p) ((2 * Q) / p)
    _ ≤ Q / p + 1 := by
        have h1 : (2 * Q) / p ≤ 2 * (Q / p) + 1 := by
          have hmod := Nat.div_add_mod Q p
          have hlt := Nat.mod_lt Q hp
          have hle : 2 * Q < p * (2 * (Q / p) + 2) := by nlinarith
          have hlt2 : (2 * Q) / p < 2 * (Q / p) + 2 :=
            (Nat.div_lt_iff_lt_mul hp).2 (by linarith)
          omega
        omega

theorem Conjectures.TwinPrimes.VaughanSingletonSquareKernel : (by
  classical
  exact
    let K := fun (q a n : ℕ) => (if n % q = a % q then (1 : ℝ) else 0) -
      (if n.Coprime q then (1 : ℝ)/(q.totient : ℝ) else 0)
    let β := fun V r : ℕ => ∑ d ∈ r.divisors.filter (fun d => V<d), ArithmeticFunction.vonMangoldt d
    ∃ p₀ : ℕ, 3≤p₀ ∧ ∀ p≥p₀, p.Prime → ∀ Q V : ℕ, p≤Q → V<p →
        let a := fun q : ℕ => if p ∣ q then 1 else (p^2) % q
        (∀ q ∈ Finset.Ioc Q (2*Q), (a q).Coprime q) ∧
        (Q : ℝ)*Real.log (p : ℝ)/2 ≤
          |(ArithmeticFunction.moebius p : ℝ)*β V p*(∑ q ∈ Finset.Ioc Q (2*Q), K q (a q) (p*p))|) := by
  classical
  refine ⟨11, by decide, ?_⟩
  intro p hp11 hp Q V hpQ hVp
  dsimp only
  have hp2 : 2 ≤ p := hp.two_le
  have hQ11 : 11 ≤ Q := le_trans hp11 hpQ
  constructor
  · intro q _
    by_cases hdvd : p ∣ q
    · simp only [hdvd, ↓reduceIte]
      exact Nat.coprime_one_left q
    · simp only [hdvd, ↓reduceIte]
      have hcop : p.Coprime q := hp.coprime_iff_not_dvd.2 hdvd
      have hcop2 : (p ^ 2).Coprime q := hcop.pow_left 2
      rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
      exact hcop2.gcd_eq_one
  · have hmu : (ArithmeticFunction.moebius p : ℝ) = -1 := by
      rw [ArithmeticFunction.moebius_apply_prime hp]
      norm_num
    have hbeta : ∑ d ∈ p.divisors.filter (fun d => V < d), ArithmeticFunction.vonMangoldt d =
        Real.log (p : ℝ) := by
      rw [hp.divisors]
      have h1_lt_p : 1 ≠ p := ne_of_lt hp.one_lt
      by_cases hV1 : V < 1
      · have hfilt : ({1, p} : Finset ℕ).filter (fun d => V < d) = {1, p} := by
          ext d
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h => h.1, fun h => ⟨h, by rcases h with rfl | rfl <;> omega⟩⟩
        rw [hfilt, Finset.sum_pair h1_lt_p, ArithmeticFunction.vonMangoldt_apply_one,
          zero_add, ArithmeticFunction.vonMangoldt_apply_prime hp]
      · have hfilt : ({1, p} : Finset ℕ).filter (fun d => V < d) = {p} := by
          ext d
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hd⟩
            · omega
            · rfl
          · rintro rfl
            exact ⟨Or.inr rfl, hVp⟩
        rw [hfilt, Finset.sum_singleton, ArithmeticFunction.vonMangoldt_apply_prime hp]
    have hsum_ge : (Q : ℝ) / 2 ≤
        ∑ q ∈ Finset.Ioc Q (2 * Q),
          ((if (p * p) % q = (if p ∣ q then 1 else (p ^ 2) % q) % q
              then (1 : ℝ) else 0) -
            (if (p * p).Coprime q then (1 : ℝ) / (q.totient : ℝ) else 0)) := by
      let Sgood := (Finset.Ioc Q (2 * Q)).filter (fun q => ¬ p ∣ q)
      have hterm : ∀ q ∈ Finset.Ioc Q (2 * Q),
          (if ¬ p ∣ q then (3 / 4 : ℝ) else 0) ≤
            (if (p * p) % q = (if p ∣ q then 1 else (p ^ 2) % q) % q
              then (1 : ℝ) else 0) -
            (if (p * p).Coprime q then (1 : ℝ) / (q.totient : ℝ) else 0) := by
        intro q hq
        have hq12 : 12 ≤ q := by
          have := (Finset.mem_Ioc.1 hq).1
          omega
        by_cases hdvd : p ∣ q
        · simp only [hdvd, not_true_eq_false, ↓reduceIte]
          have hnot_mod : (p * p) % q ≠ 1 % q := by
            intro heq
            have h1mod : 1 % q = 1 := Nat.mod_eq_of_lt (by omega)
            rw [h1mod] at heq
            have hp_div_mod : p ∣ (p * p) % q :=
              (Nat.dvd_mod_iff hdvd).2 (dvd_mul_left p p)
            rw [heq] at hp_div_mod
            exact hp.not_dvd_one hp_div_mod
          have hnot_cop : ¬ (p * p).Coprime q := by
            intro hcop
            have hd : p ∣ Nat.gcd (p * p) q := Nat.dvd_gcd (dvd_mul_left p p) hdvd
            rw [hcop.gcd_eq_one] at hd
            exact hp.not_dvd_one hd
          simp only [hnot_mod, hnot_cop, ↓reduceIte, sub_self, le_refl]
        · simp only [hdvd, not_false_eq_true, ↓reduceIte]
          have hmod_eq : (p * p) % q = ((p ^ 2) % q) % q := by
            rw [Nat.mod_mod, sq]
          have hcop : (p * p).Coprime q := by
            have hc : p.Coprime q := hp.coprime_iff_not_dvd.2 hdvd
            exact hc.mul_left hc
          rw [if_pos hmod_eq, if_pos hcop]
          have htot4 : (4 : ℝ) ≤ (q.totient : ℝ) := by
            exact_mod_cast totient_ge_four_of_ge_twelve hq12
          have hinv : (1 : ℝ) / (q.totient : ℝ) ≤ 1 / 4 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) htot4
          linarith
      have hsum1 := Finset.sum_le_sum hterm
      have hsum_good : ∑ q ∈ Finset.Ioc Q (2 * Q), (if ¬ p ∣ q then (3 / 4 : ℝ) else 0) =
          (3 / 4 : ℝ) * (Sgood.card : ℝ) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        ring
      have hcard_good : (9 / 11 : ℝ) * (Q : ℝ) ≤ (Sgood.card : ℝ) := by
        have htot_card : (Finset.Ioc Q (2 * Q)).card = Q := by
          rw [Nat.card_Ioc]; omega
        have hpart : Sgood.card + ((Finset.Ioc Q (2 * Q)).filter (fun q => p ∣ q)).card = Q := by
          have h1 := Finset.card_filter_add_card_filter_not (s := Finset.Ioc Q (2 * Q))
            (p := fun q => p ∣ q)
          rw [htot_card] at h1
          dsimp [Sgood]
          omega
        have hbad := card_mul_Ioc_le p Q (by omega)
        have h11bad : 11 * (Q / p + 1) ≤ 2 * Q := by
          have hmul : 11 * (Q / p) ≤ p * (Q / p) := Nat.mul_le_mul_right (Q / p) hp11
          have hdiv : p * (Q / p) ≤ Q := Nat.mul_div_le Q p
          omega
        have h9 : 9 * Q ≤ 11 * Sgood.card := by omega
        have h9R : (9 : ℝ) * (Q : ℝ) ≤ 11 * (Sgood.card : ℝ) := by exact_mod_cast h9
        linarith
      have hQ0 : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg Q
      linarith
    rw [hmu, hbeta]
    have hlogp_pos : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    have hQ0 : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg Q
    have hsum_nn : 0 ≤ ∑ q ∈ Finset.Ioc Q (2 * Q),
        ((if (p * p) % q = (if p ∣ q then 1 else (p ^ 2) % q) % q
            then (1 : ℝ) else 0) -
          (if (p * p).Coprime q then (1 : ℝ) / (q.totient : ℝ) else 0)) := by
      linarith
    have habs : |(-1 : ℝ) * Real.log (p : ℝ) *
        (∑ q ∈ Finset.Ioc Q (2 * Q),
          ((if (p * p) % q = (if p ∣ q then 1 else (p ^ 2) % q) % q
              then (1 : ℝ) else 0) -
            (if (p * p).Coprime q then (1 : ℝ) / (q.totient : ℝ) else 0)))| =
        Real.log (p : ℝ) *
        (∑ q ∈ Finset.Ioc Q (2 * Q),
          ((if (p * p) % q = (if p ∣ q then 1 else (p ^ 2) % q) % q
              then (1 : ℝ) else 0) -
            (if (p * p).Coprime q then (1 : ℝ) / (q.totient : ℝ) else 0))) := by
      rw [neg_one_mul, neg_mul, abs_neg, abs_of_nonneg (mul_nonneg hlogp_pos hsum_nn)]
    rw [habs]
    have hmul := mul_le_mul_of_nonneg_left hsum_ge hlogp_pos
    linarith
