import Mathlib
import Conjectures.Goldbach.Ogp07CancellationBoth.MrtSieve

namespace Conjectures.Goldbach.Ogp07.Mrt

open Finset Real Complex Filter Topology
open scoped Classical BigOperators
open AnalyticNumberTheory.PrimeDistribution

noncomputable section

/-- Nonnegative finite-union sum upper bound (replacement for missing `Finset.sum_union_le`). -/
lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) : (∑ x ∈ s ∪ t, f x) ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hinter : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg fun x _ => hf x
  linarith

/-- Nonnegative image sum upper bound. -/
lemma sum_image_le_of_nonneg {α β : Type*} [DecidableEq β] {s : Finset α} {g : α → β} {f : β → ℝ}
    (hf : ∀ y, 0 ≤ f y) : (∑ y ∈ s.image g, f y) ≤ ∑ x ∈ s, f (g x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    by_cases hmem : g a ∈ s'.image g
    · rw [Finset.insert_eq_of_mem hmem]
      linarith [hf (g a)]
    · rw [Finset.sum_insert hmem]
      linarith

/-- Nonnegative `biUnion` sum upper bound. -/
lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] {s : Finset α} {t : α → Finset β}
    {f : β → ℝ} (hf : ∀ y, 0 ≤ f y) :
    (∑ y ∈ s.biUnion t, f y) ≤ ∑ x ∈ s, ∑ y ∈ t x, f y := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_of_nonneg hf).trans (add_le_add le_rfl ih)

/-- Nonnegative real product monotonicity. -/
lemma prod_le_prod_nonneg {α : Type*} {s : Finset α} {f g : α → ℝ}
    (hf : ∀ x ∈ s, 0 ≤ f x) (hfg : ∀ x ∈ s, f x ≤ g x) :
    (∏ x ∈ s, f x) ≤ ∏ x ∈ s, g x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s')
    have hfga := hfg a (Finset.mem_insert_self a s')
    have hps' : 0 ≤ ∏ x ∈ s', f x := Finset.prod_nonneg fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have hih := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)) (fun x hx => hfg x (Finset.mem_insert_of_mem hx))
    exact mul_le_mul hfga hih hps' (hfa.trans hfga)

/-!
# MrtHalaszA: Generalized von Mangoldt `Λ_g`, Dirichlet Series, Product Identity & Euler Product Bound

Self-contained algebraic and Dirichlet-series foundation for Halász's Mean Value Theorem:
1. Recursive local coefficients `logDerivCoeff g p k` and generalized von Mangoldt function `lambdaG g n`
   with `‖logDerivCoeff g p k‖ ≤ 2^k - 1`, finite exact convolution identity
   `∑_{d ∣ n} Λ_g(d) g(n/d) = g(n) log n`, Chebyshev bound `∑_{n ≤ N} ‖Λ_g(n)‖ ≤ 14 N`,
   and prime-power tail `∑_{n ≤ N, ¬Prime n} ‖Λ_g(n)‖ / n ≤ 96` (for `g(2^k) = 0`).
2. Dirichlet series `dirSeries a s = ∑' n, a n * exp(-s log n)` for `1 < s.re`:
   dyadic summability bounds, exact product identity `G_1(s) = L_g(s) * G(s)`,
   and finite-product Euler upper bound `‖G(σ + it)‖ ≤ C_E / (σ - 1) * exp(-D(⌊e^{1/(σ-1)}⌋, g, t))`.
-/

/-! ## Section 1: Generalized von Mangoldt Function `Λ_g` -/

/-- Recursive local coefficients for `-G_p'/G_p` at a prime `p`:
`c_{p,0} = 0`, `c_{p,k+1} = (k+1) g(p^{k+1}) - ∑_{j=1}^k c_{p,j} g(p^{k+1-j})`. -/
def logDerivCoeff (g : ℕ → ℂ) (p : ℕ) : ℕ → ℂ
  | 0 => 0
  | k + 1 => ((k + 1 : ℕ) : ℂ) * g (p ^ (k + 1)) -
      ∑ j ∈ (Finset.Icc 1 k).attach, logDerivCoeff g p j.1 * g (p ^ (k + 1 - j.1))
termination_by k => k
decreasing_by
  have := (Finset.mem_Icc.mp j.2).2; omega

lemma logDerivCoeff_zero (g : ℕ → ℂ) (p : ℕ) : logDerivCoeff g p 0 = 0 := by
  rw [logDerivCoeff]

lemma logDerivCoeff_succ (g : ℕ → ℂ) (p k : ℕ) :
    logDerivCoeff g p (k + 1) = ((k + 1 : ℕ) : ℂ) * g (p ^ (k + 1)) -
      ∑ j ∈ Finset.Icc 1 k, logDerivCoeff g p j * g (p ^ (k + 1 - j)) := by
  rw [logDerivCoeff]
  congr 1
  exact Finset.sum_attach (Finset.Icc 1 k) (fun j => logDerivCoeff g p j * g (p ^ (k + 1 - j)))

lemma logDerivCoeff_one (g : ℕ → ℂ) (p : ℕ) : logDerivCoeff g p 1 = g p := by
  rw [logDerivCoeff_succ]
  simp

lemma sum_logDerivCoeff_mul {g : ℕ → ℂ} (hg1 : g 1 = 1) (p : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (∑ j ∈ Finset.Icc 1 k, logDerivCoeff g p j * g (p ^ (k - j))) = (k : ℂ) * g (p ^ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  simp only [Nat.sub_self, pow_zero, hg1, mul_one]
  rw [logDerivCoeff_succ]
  ring

private lemma sum_pow_two_sub_one (m : ℕ) :
    (∑ j ∈ Finset.Icc 1 m, ((2 : ℝ) ^ j - 1)) = (2 : ℝ) ^ (m + 1) - 2 - (m : ℝ) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), ih]
    push_cast; ring

lemma norm_logDerivCoeff_le {g : ℕ → ℂ} (hg : ∀ n : ℕ, 0 < n → ‖g n‖ ≤ 1)
    {p : ℕ} (hp : 1 ≤ p) (k : ℕ) :
    ‖logDerivCoeff g p k‖ ≤ (2 : ℝ) ^ k - 1 := by
  induction k using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [logDerivCoeff_zero]; simp
    | succ m =>
      rw [logDerivCoeff_succ]
      have hpow_pos : ∀ r : ℕ, 0 < p ^ r := fun r => pow_pos (by omega) r
      have h1 : ‖((m + 1 : ℕ) : ℂ) * g (p ^ (m + 1))‖ ≤ ((m + 1 : ℕ) : ℝ) := by
        rw [norm_mul, Complex.norm_natCast]
        exact (mul_le_mul_of_nonneg_left (hg _ (hpow_pos _)) (Nat.cast_nonneg _)).trans_eq (mul_one _)
      have h2 : ‖∑ j ∈ Finset.Icc 1 m, logDerivCoeff g p j * g (p ^ (m + 1 - j))‖ ≤
          ∑ j ∈ Finset.Icc 1 m, ((2 : ℝ) ^ j - 1) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
        have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
        rw [norm_mul]
        have hrec := ih j (by omega)
        have hgn : ‖g (p ^ (m + 1 - j))‖ ≤ 1 := hg _ (hpow_pos _)
        have hnn : 0 ≤ (2 : ℝ) ^ j - 1 := by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
          linarith
        exact (mul_le_mul hrec hgn (norm_nonneg _) hnn).trans_eq (mul_one _)
      calc
        ‖((m + 1 : ℕ) : ℂ) * g (p ^ (m + 1)) -
            ∑ j ∈ Finset.Icc 1 m, logDerivCoeff g p j * g (p ^ (m + 1 - j))‖
          ≤ ‖((m + 1 : ℕ) : ℂ) * g (p ^ (m + 1))‖ +
            ‖∑ j ∈ Finset.Icc 1 m, logDerivCoeff g p j * g (p ^ (m + 1 - j))‖ := norm_sub_le _ _
        _ ≤ ((m + 1 : ℕ) : ℝ) + ∑ j ∈ Finset.Icc 1 m, ((2 : ℝ) ^ j - 1) := add_le_add h1 h2
        _ = (2 : ℝ) ^ (m + 1) - 1 := by rw [sum_pow_two_sub_one]; push_cast; ring

lemma logDerivCoeff_eq_zero_of_vanish {g : ℕ → ℂ} {p : ℕ}
    (hvan : ∀ k : ℕ, 1 ≤ k → g (p ^ k) = 0) (k : ℕ) :
    logDerivCoeff g p k = 0 := by
  induction k using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact logDerivCoeff_zero g p
    | succ m =>
      rw [logDerivCoeff_succ, hvan (m + 1) (by omega), mul_zero, zero_sub]
      have hsum : (∑ j ∈ Finset.Icc 1 m, logDerivCoeff g p j * g (p ^ (m + 1 - j))) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
        rw [ih j (by omega), zero_mul]
      rw [hsum, neg_zero]

/-- Generalized von Mangoldt function `Λ_g(n)` supported on prime powers `n = p^k` (`k ≥ 1`). -/
def lambdaG (g : ℕ → ℂ) (n : ℕ) : ℂ :=
  if ∃ p k, Nat.Prime p ∧ 1 ≤ k ∧ n = p ^ k then
    logDerivCoeff g n.minFac (n.factorization n.minFac) * (Real.log (n.minFac : ℝ) : ℂ)
  else 0

lemma minFac_prime_pow {p k : ℕ} (hp : Nat.Prime p) (hk : 1 ≤ k) :
    (p ^ k).minFac = p := by
  have hne1 : p ^ k ≠ 1 := by
    have hp2 : 2 ≤ p := hp.two_le
    have : 2 ^ 1 ≤ p ^ k := Nat.pow_le_pow_left hp2 1 |>.trans (Nat.pow_le_pow_right hp.pos hk)
    omega
  have hmf_p : Nat.Prime (p ^ k).minFac := Nat.minFac_prime hne1
  have hdvd : (p ^ k).minFac ∣ p := hmf_p.dvd_of_dvd_pow (Nat.minFac_dvd (p ^ k))
  exact (Nat.prime_dvd_prime_iff_eq hmf_p hp).mp hdvd

lemma lambdaG_prime_pow (g : ℕ → ℂ) {p k : ℕ} (hp : Nat.Prime p) (hk : 1 ≤ k) :
    lambdaG g (p ^ k) = logDerivCoeff g p k * (Real.log (p : ℝ) : ℂ) := by
  unfold lambdaG
  have hex : ∃ p' k', Nat.Prime p' ∧ 1 ≤ k' ∧ p ^ k = p' ^ k' := ⟨p, k, hp, hk, rfl⟩
  simp only [hex, ↓reduceIte, minFac_prime_pow hp hk]
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp.factorization_self, mul_one]

lemma lambdaG_prime (g : ℕ → ℂ) {p : ℕ} (hp : Nat.Prime p) :
    lambdaG g p = g p * (Real.log (p : ℝ) : ℂ) := by
  have h := lambdaG_prime_pow g hp (k := 1) le_rfl
  simpa [pow_one, logDerivCoeff_one] using h

lemma lambdaG_eq_zero_of_not_prime_pow (g : ℕ → ℂ) {n : ℕ}
    (h : ¬ ∃ p k, Nat.Prime p ∧ 1 ≤ k ∧ n = p ^ k) : lambdaG g n = 0 := by
  unfold lambdaG; simp only [h, ↓reduceIte]

lemma lambdaG_zero (g : ℕ → ℂ) : lambdaG g 0 = 0 := by
  refine lambdaG_eq_zero_of_not_prime_pow g ?_
  rintro ⟨p, k, hp, _, h0⟩
  exact (pow_pos hp.pos k).ne' h0.symm

lemma lambdaG_one (g : ℕ → ℂ) : lambdaG g 1 = 0 := by
  refine lambdaG_eq_zero_of_not_prime_pow g ?_
  rintro ⟨p, k, hp, hk, h1⟩
  have : 2 ≤ p ^ k := (hp.two_le).trans (Nat.le_self_pow (by omega : k ≠ 0) p)
  omega

/-- Exact finite algebraic identity: for multiplicative `g` (`g 1 = 1`) and `n ≥ 1`,
`∑_{d ∣ n} Λ_g(d) g(n/d) = g(n) log n`. -/
theorem sum_divisors_lambdaG_mul {g : ℕ → ℂ}
    (hg_mul : ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → g (a * b) = g a * g b)
    (hg1 : g 1 = 1) {n : ℕ} (hn : 1 ≤ n) :
    (∑ d ∈ n.divisors, lambdaG g d * g (n / d)) = g n * (Real.log (n : ℝ) : ℂ) := by
  have hn0 : n ≠ 0 := by omega
  let Pset := n.divisors.filter (fun d => ∃ p k, Nat.Prime p ∧ 1 ≤ k ∧ d = p ^ k)
  have hfilt : (∑ d ∈ n.divisors, lambdaG g d * g (n / d)) =
      ∑ d ∈ Pset, lambdaG g d * g (n / d) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun d _ hd => ?_
    have hnot : ¬ ∃ p k, Nat.Prime p ∧ 1 ≤ k ∧ d = p ^ k := fun hex =>
      hd (Finset.mem_filter.mpr ⟨‹_›, hex⟩)
    rw [lambdaG_eq_zero_of_not_prime_pow g hnot, zero_mul]
  rw [hfilt]
  -- Biject sigma (p ∈ n.primeFactors, j ∈ Icc 1 (n.factorization p)) onto Pset via (p, j) ↦ p^j
  let S := n.primeFactors.sigma (fun p => Finset.Icc 1 (n.factorization p))
  have hbij : (∑ d ∈ Pset, lambdaG g d * g (n / d)) =
      ∑ x ∈ S, lambdaG g (x.1 ^ x.2) * g (n / x.1 ^ x.2) := by
    symm
    refine Finset.sum_bij (fun x _ => x.1 ^ x.2) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hp, hj⟩ := Finset.mem_sigma.mp hx
      have hpp : Nat.Prime x.1 := Nat.prime_of_mem_primeFactors hp
      obtain ⟨hj1, hjle⟩ := Finset.mem_Icc.mp hj
      have hdvd : x.1 ^ x.2 ∣ n := (hpp.pow_dvd_iff_le_factorization hn0).mpr hjle
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hn0⟩, ⟨x.1, x.2, hpp, hj1, rfl⟩⟩
    · intro x₁ h1 x₂ h2 heq
      obtain ⟨hp1, hj1⟩ := Finset.mem_sigma.mp h1
      obtain ⟨hp2, hj2⟩ := Finset.mem_sigma.mp h2
      have hpp1 := Nat.prime_of_mem_primeFactors hp1
      have hpp2 := Nat.prime_of_mem_primeFactors hp2
      have hk1 : 1 ≤ x₁.2 := (Finset.mem_Icc.mp hj1).1
      have hk2 : 1 ≤ x₂.2 := (Finset.mem_Icc.mp hj2).1
      have hpeq : x₁.1 = x₂.1 := by
        have := congrArg Nat.minFac heq
        rwa [minFac_prime_pow hpp1 hk1, minFac_prime_pow hpp2 hk2] at this
      have hkeq : x₁.2 = x₂.2 := by
        have := congrArg (fun m => m.factorization x₁.1) heq
        rw [← hpeq, Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply,
          Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, hpp1.factorization_self, mul_one, mul_one] at this
        exact this
      exact Sigma.ext hpeq (heq_of_eq hkeq)
    · intro d hd
      obtain ⟨hd_div, p, k, hpp, hk, rfl⟩ := Finset.mem_filter.mp hd
      have hdn : p ^ k ∣ n := Nat.dvd_of_mem_divisors hd_div
      have hpn : p ∣ n := (dvd_pow_self p (by omega : k ≠ 0)).trans hdn
      have hp_mem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hpn, hn0⟩
      have hk_le : k ≤ n.factorization p := (hpp.pow_dvd_iff_le_factorization hn0).mp hdn
      exact ⟨⟨p, k⟩, Finset.mem_sigma.mpr ⟨hp_mem, Finset.mem_Icc.mpr ⟨hk, hk_le⟩⟩, rfl⟩
    · intro _ _; rfl
  rw [hbij, Finset.sum_sigma]
  have hinner : ∀ p ∈ n.primeFactors,
      (∑ j ∈ Finset.Icc 1 (n.factorization p), lambdaG g (p ^ j) * g (n / p ^ j)) =
        g n * ((n.factorization p : ℂ) * (Real.log (p : ℝ) : ℂ)) := by
    intro p hp
    have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    set e : ℕ := n.factorization p
    have he1 : 1 ≤ e := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp))
    set m : ℕ := n / p ^ e
    have hpow_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
    have hmul_eq : p ^ e * m = n := Nat.mul_div_cancel' hpow_dvd
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · rw [h0, mul_zero] at hmul_eq; omega
      · exact hpos
    have hcop_pm : Nat.Coprime p m :=
      hpp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hpp hn0)
    have hgn : g n = g (p ^ e) * g m := by
      rw [← hmul_eq]
      exact hg_mul (p ^ e) m (pow_pos hpp.pos e) hm_pos (hcop_pm.pow_left e)
    have hterm : ∀ j ∈ Finset.Icc 1 e,
        lambdaG g (p ^ j) * g (n / p ^ j) =
          (g m * (Real.log (p : ℝ) : ℂ)) * (logDerivCoeff g p j * g (p ^ (e - j))) := by
      intro j hj
      obtain ⟨hj1, hje⟩ := Finset.mem_Icc.mp hj
      rw [lambdaG_prime_pow g hpp hj1]
      have hdiv_eq : n / p ^ j = p ^ (e - j) * m := by
        have h1 : n = p ^ j * (p ^ (e - j) * m) := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hje, hmul_eq]
        rw [h1, Nat.mul_div_cancel_left _ (pow_pos hpp.pos j)]
      rw [hdiv_eq, hg_mul (p ^ (e - j)) m (pow_pos hpp.pos _) hm_pos (hcop_pm.pow_left _)]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_logDerivCoeff_mul hg1 p he1, hgn]
    ring
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  congr 1
  have hlog_eq : Real.log (n : ℝ) = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log (p : ℝ) := by
    have hfac := Nat.prod_primeFactors_pow_factorization hn0
    conv_lhs => rw [hfac]
    rw [Nat.cast_prod, Real.log_prod]
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [Nat.cast_pow, Real.log_pow]
    · intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      exact Nat.cast_ne_zero.mpr (pow_pos hpp.pos _).ne'
  rw [hlog_eq]
  push_cast
  rfl

/-- Chebyshev bound for `Λ_g`: if `g` is 1-bounded and `g(2^k) = 0` for `k ≥ 1`, then
`∑_{n=1}^N ‖Λ_g(n)‖ ≤ 14 * N`. -/
theorem sum_norm_lambdaG_le {g : ℕ → ℂ}
    (hg : ∀ n : ℕ, 0 < n → ‖g n‖ ≤ 1)
    (hg2 : ∀ k : ℕ, 1 ≤ k → g (2 ^ k) = 0) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, ‖lambdaG g n‖) ≤ 14 * (N : ℝ) := by
  by_cases hN0 : N = 0
  · subst hN0; simp
  have hN1 : 1 ≤ N := by omega
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  -- Split Icc 1 N into k=1 (primes), k=2 (squares of odd primes), k≥3 (higher odd prime powers)
  let A1 := (Finset.Icc 1 N).filter (fun n => Nat.Prime n)
  let A2 := (Finset.Icc 1 N).filter (fun n => ∃ p, Nat.Prime p ∧ 3 ≤ p ∧ n = p ^ 2)
  let A3 := (Finset.Icc 1 N).filter (fun n => ∃ p k, Nat.Prime p ∧ 3 ≤ p ∧ 3 ≤ k ∧ n = p ^ k)
  have hcover : (∑ n ∈ Finset.Icc 1 N, ‖lambdaG g n‖) ≤
      (∑ n ∈ A1, ‖lambdaG g n‖) + (∑ n ∈ A2, ‖lambdaG g n‖) + (∑ n ∈ A3, ‖lambdaG g n‖) := by
    have hsub : (Finset.Icc 1 N).filter (fun n => lambdaG g n ≠ 0) ⊆ A1 ∪ (A2 ∪ A3) := by
      intro n hn
      obtain ⟨hI, hne⟩ := Finset.mem_filter.mp hn
      have hex : ∃ p k, Nat.Prime p ∧ 1 ≤ k ∧ n = p ^ k := by
        by_contra hnot
        exact hne (lambdaG_eq_zero_of_not_prime_pow g hnot)
      obtain ⟨p, k, hpp, hk, rfl⟩ := hex
      have hpne2 : p ≠ 2 := by
        rintro rfl
        rw [lambdaG_prime_pow g hpp hk, logDerivCoeff_eq_zero_of_vanish hg2 k, zero_mul] at hne
        exact hne rfl
      have hp3 : 3 ≤ p := by have := hpp.two_le; omega
      rcases (show k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | hk3
      · rw [pow_one] at hI ⊢
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hI, hpp⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hI, ⟨p, hpp, hp3, rfl⟩⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hI, ⟨p, k, hpp, hp3, hk3, rfl⟩⟩))
    have heq_f : (∑ n ∈ Finset.Icc 1 N, ‖lambdaG g n‖) =
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n => lambdaG g n ≠ 0), ‖lambdaG g n‖ := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun n _ hn => ?_
      have h0 : lambdaG g n = 0 := by
        by_contra hne; exact hn (Finset.mem_filter.mpr ⟨‹_›, hne⟩)
      rw [h0, norm_zero]
    rw [heq_f]
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)).trans ?_
    refine (sum_union_le_of_nonneg (fun _ => norm_nonneg _)).trans ?_
    have := sum_union_le_of_nonneg (s := A2) (t := A3) (f := fun n => ‖lambdaG g n‖) (fun _ => norm_nonneg _)
    linarith
  -- Piece 1: primes ≤ N -> ≤ 2 * N
  have hB1 : (∑ n ∈ A1, ‖lambdaG g n‖) ≤ 2 * (N : ℝ) := by
    have hA1_eq : A1 = (Finset.Icc 2 N).filter Nat.Prime := by
      ext p; simp only [A1, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun ⟨⟨_, h2⟩, hp⟩ => ⟨⟨hp.two_le, h2⟩, hp⟩, fun ⟨⟨h1, h2⟩, hp⟩ => ⟨⟨by omega, h2⟩, hp⟩⟩
    rw [hA1_eq]
    refine (Finset.sum_le_sum fun p hp => ?_).trans (sum_log_primes_le N)
    have hpp := (Finset.mem_filter.mp hp).2
    rw [lambdaG_prime g hpp, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast hpp.one_lt.le))]
    exact (mul_le_mul_of_nonneg_right (hg p hpp.pos) (Real.log_nonneg (by exact_mod_cast hpp.one_lt.le))).trans_eq
      (one_mul _)
  -- Piece 2: squares of odd primes ≤ N -> ≤ 8 * N
  have hB2 : (∑ n ∈ A2, ‖lambdaG g n‖) ≤ 8 * (N : ℝ) := by
    let P2 := (Finset.Icc 2 (Nat.sqrt N)).filter Nat.Prime
    have hsub2 : A2 ⊆ P2.image (fun p => p ^ 2) := by
      intro n hn
      obtain ⟨hI, p, hpp, _, rfl⟩ := Finset.mem_filter.mp hn
      have hp2N : p * p ≤ N := by simpa [pow_two] using (Finset.mem_Icc.mp hI).2
      exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.two_le, Nat.le_sqrt.mpr hp2N⟩, hpp⟩, rfl⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ => norm_nonneg _)).trans ?_
    refine (sum_image_le_of_nonneg (fun _ => norm_nonneg _)).trans ?_
    have hterm2 : (∑ p ∈ P2, ‖lambdaG g (p ^ 2)‖) ≤ 4 * ∑ p ∈ P2, Real.log (p : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      have hpp := (Finset.mem_filter.mp hp).2
      have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
      rw [lambdaG_prime_pow g hpp (by omega), norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog_nn]
      have hcoeff : ‖logDerivCoeff g p 2‖ ≤ 4 :=
        (norm_logDerivCoeff_le hg hpp.pos 2).trans (by norm_num)
      exact mul_le_mul_of_nonneg_right hcoeff hlog_nn
    refine hterm2.trans ?_
    have hth := sum_log_primes_le (Nat.sqrt N)
    have hsqN : (Nat.sqrt N : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sqrt_le_self N
    nlinarith
  -- Piece 3: p^k ≤ N with p ≥ 3, k ≥ 3 -> ≤ 4 * N
  have hB3 : (∑ n ∈ A3, ‖lambdaG g n‖) ≤ 4 * (N : ℝ) := by
    let M3 : ℕ := ⌊(N : ℝ) ^ (1 / 3 : ℝ)⌋₊
    let P3 := (Finset.Icc 2 M3).filter (fun p => Nat.Prime p ∧ 3 ≤ p)
    let Pairs := P3.sigma (fun p => Finset.Icc 3 (Nat.log p N))
    have hsub3 : A3 ⊆ Pairs.image (fun x => x.1 ^ x.2) := by
      intro n hn
      obtain ⟨hI, p, k, hpp, hp3, hk3, rfl⟩ := Finset.mem_filter.mp hn
      have hpkN : p ^ k ≤ N := (Finset.mem_Icc.mp hI).2
      have hp3N : p ^ 3 ≤ N := (Nat.pow_le_pow_right hpp.pos hk3).trans hpkN
      have hpM3 : p ≤ M3 := by
        refine Nat.le_floor ?_
        have h1 : (p : ℝ) ^ (3 : ℕ) ≤ (N : ℝ) := by exact_mod_cast hp3N
        have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 3 by norm_num)
        rwa [← Real.rpow_natCast (p : ℝ), ← Real.rpow_mul (Nat.cast_nonneg p),
          show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
      have hk_log : k ≤ Nat.log p N := Nat.le_log_of_pow_le hpp.one_lt hpkN
      exact Finset.mem_image.mpr ⟨⟨p, k⟩, Finset.mem_sigma.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.two_le, hpM3⟩, hpp, hp3⟩,
         Finset.mem_Icc.mpr ⟨hk3, hk_log⟩⟩, rfl⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub3 (fun _ _ _ => norm_nonneg _)).trans ?_
    refine (sum_image_le_of_nonneg (fun _ => norm_nonneg _)).trans ?_
    rw [Finset.sum_sigma]
    have hinner3 : ∀ p ∈ P3,
        (∑ k ∈ Finset.Icc 3 (Nat.log p N), ‖lambdaG g (p ^ k)‖) ≤
          (2 * (N : ℝ) ^ (2 / 3 : ℝ)) * Real.log (p : ℝ) := by
      intro p hp
      obtain ⟨_, hpp, hp3⟩ := Finset.mem_filter.mp hp
      have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
      set K : ℕ := Nat.log p N
      have hsum2 : (∑ k ∈ Finset.Icc 3 K, ‖lambdaG g (p ^ k)‖) ≤
          (∑ k ∈ Finset.Icc 3 K, (2 : ℝ) ^ k) * Real.log (p : ℝ) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun k hk => ?_
        have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
        rw [lambdaG_prime_pow g hpp hk1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog_nn]
        have hcoeff : ‖logDerivCoeff g p k‖ ≤ (2 : ℝ) ^ k := by
          linarith [norm_logDerivCoeff_le hg hpp.pos k]
        exact mul_le_mul_of_nonneg_right hcoeff hlog_nn
      refine hsum2.trans (mul_le_mul_of_nonneg_right ?_ hlog_nn)
      have hsub_rng : Finset.Icc 3 K ⊆ Finset.range (K + 1) := by
        intro k hk; exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).2; omega)
      have hgeom : (∑ k ∈ Finset.Icc 3 K, (2 : ℝ) ^ k) ≤ 2 * (2 : ℝ) ^ K := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_rng (fun _ _ _ => by positivity)).trans ?_
        rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
        ring_nf; linarith
      have h2K_le : (2 : ℝ) ^ K ≤ (N : ℝ) ^ (2 / 3 : ℝ) := by
        have hpKN : p ^ K ≤ N := Nat.pow_log_le_self p hN0
        have h8p2 : 2 ^ 3 ≤ p ^ 2 := by nlinarith
        have hpow_nat : (2 ^ K) ^ 3 ≤ N ^ 2 := by
          calc
            (2 ^ K) ^ 3 = (2 ^ 3) ^ K := by rw [← pow_mul, mul_comm, pow_mul]
            _ ≤ (p ^ 2) ^ K := Nat.pow_le_pow_left h8p2 K
            _ = (p ^ K) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
            _ ≤ N ^ 2 := Nat.pow_le_pow_left hpKN 2
        have h1 : ((2 : ℝ) ^ K) ^ (3 : ℕ) ≤ (N : ℝ) ^ (2 : ℕ) := by exact_mod_cast hpow_nat
        have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 3 by norm_num)
        rw [← Real.rpow_natCast ((2 : ℝ) ^ K), ← Real.rpow_mul (by positivity),
          show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one,
          ← Real.rpow_natCast (N : ℝ), ← Real.rpow_mul (Nat.cast_nonneg N),
          show ((2 : ℕ) : ℝ) * (1 / 3 : ℝ) = (2 / 3 : ℝ) by norm_num] at h2
        exact h2
      linarith
    refine (Finset.sum_le_sum hinner3).trans ?_
    rw [← Finset.mul_sum]
    have hP3_sub : P3 ⊆ (Finset.Icc 2 M3).filter Nat.Prime := fun p hp =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩
    have hsum_p : (∑ p ∈ P3, Real.log (p : ℝ)) ≤ 2 * (N : ℝ) ^ (1 / 3 : ℝ) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hP3_sub
        (fun p hp _ => Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le))).trans ?_
      refine (sum_log_primes_le M3).trans ?_
      have hM3le : (M3 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
      linarith
    calc
      (2 * (N : ℝ) ^ (2 / 3 : ℝ)) * ∑ p ∈ P3, Real.log (p : ℝ)
        ≤ (2 * (N : ℝ) ^ (2 / 3 : ℝ)) * (2 * (N : ℝ) ^ (1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_p (by positivity)
      _ = 4 * ((N : ℝ) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ)) := by ring
      _ = 4 * (N : ℝ) := by
          rw [← Real.rpow_add hNR, show (2 / 3 : ℝ) + 1 / 3 = 1 by norm_num, Real.rpow_one]
  linarith

/-- Prime-power reciprocal tail for `Λ_g`: for 1-bounded `g` with `g(2^k) = 0`,
`∑_{n ≤ N, ¬Prime n} ‖Λ_g(n)‖ / n ≤ 96`. -/
theorem sum_norm_lambdaG_not_prime_div_le {g : ℕ → ℂ}
    (hg : ∀ n : ℕ, 0 < n → ‖g n‖ ≤ 1)
    (hg2 : ∀ k : ℕ, 1 ≤ k → g (2 ^ k) = 0) (N : ℕ) :
    (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Prime), ‖lambdaG g n‖ / (n : ℝ)) ≤ 96 := by
  by_cases hN0 : N = 0
  · subst hN0; simp
  let P_odd := (Finset.Icc 2 N).filter (fun p => Nat.Prime p ∧ 3 ≤ p)
  let Pairs := P_odd.sigma (fun p => Finset.Icc 2 (Nat.log p N))
  have hsub : ((Finset.Icc 1 N).filter (fun n => ¬ n.Prime)).filter (fun n => lambdaG g n ≠ 0) ⊆
      Pairs.image (fun x => x.1 ^ x.2) := by
    intro n hn
    obtain ⟨hn1, hne⟩ := Finset.mem_filter.mp hn
    obtain ⟨hI, hnp⟩ := Finset.mem_filter.mp hn1
    have hex : ∃ p k, Nat.Prime p ∧ 1 ≤ k ∧ n = p ^ k := by
      by_contra hnot; exact hne (lambdaG_eq_zero_of_not_prime_pow g hnot)
    obtain ⟨p, k, hpp, hk, rfl⟩ := hex
    have hpne2 : p ≠ 2 := by
      rintro rfl
      rw [lambdaG_prime_pow g hpp hk, logDerivCoeff_eq_zero_of_vanish hg2 k, zero_mul] at hne
      exact hne rfl
    have hp3 : 3 ≤ p := by have := hpp.two_le; omega
    have hk2 : 2 ≤ k := by
      by_contra hklt
      have hk1 : k = 1 := by omega
      subst hk1; rw [pow_one] at hnp; exact hnp hpp
    have hpN : p ≤ N := (Nat.le_self_pow (by omega : k ≠ 0) p).trans (Finset.mem_Icc.mp hI).2
    have hk_log : k ≤ Nat.log p N := Nat.le_log_of_pow_le hpp.one_lt (Finset.mem_Icc.mp hI).2
    exact Finset.mem_image.mpr ⟨⟨p, k⟩, Finset.mem_sigma.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.two_le, hpN⟩, hpp, hp3⟩,
       Finset.mem_Icc.mpr ⟨hk2, hk_log⟩⟩, rfl⟩
  have heq_f : (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Prime), ‖lambdaG g n‖ / (n : ℝ)) =
      ∑ n ∈ ((Finset.Icc 1 N).filter (fun n => ¬ n.Prime)).filter (fun n => lambdaG g n ≠ 0),
        ‖lambdaG g n‖ / (n : ℝ) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun n _ hn => ?_
    have h0 : lambdaG g n = 0 := by by_contra hne; exact hn (Finset.mem_filter.mpr ⟨‹_›, hne⟩)
    rw [h0, norm_zero, zero_div]
  rw [heq_f]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
  refine (sum_image_le_of_nonneg (fun _ => by positivity)).trans ?_
  rw [Finset.sum_sigma]
  have hinner : ∀ p ∈ P_odd,
      (∑ k ∈ Finset.Icc 2 (Nat.log p N), ‖lambdaG g (p ^ k)‖ / ((p ^ k : ℕ) : ℝ)) ≤
        12 * Real.log (p : ℝ) / ((p : ℝ) ^ 2) := by
    intro p hp
    obtain ⟨_, hpp, hp3⟩ := Finset.mem_filter.mp hp
    have hp3R : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
    set K : ℕ := Nat.log p N
    have hterm : ∀ k ∈ Finset.Icc 2 K,
        ‖lambdaG g (p ^ k)‖ / ((p ^ k : ℕ) : ℝ) ≤ Real.log (p : ℝ) * ((2 : ℝ) / (p : ℝ)) ^ k := by
      intro k hk
      have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
      rw [lambdaG_prime_pow g hpp hk1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog_nn,
        Nat.cast_pow, div_pow]
      have hc : ‖logDerivCoeff g p k‖ ≤ (2 : ℝ) ^ k := by linarith [norm_logDerivCoeff_le hg hpp.pos k]
      calc
        ‖logDerivCoeff g p k‖ * Real.log (p : ℝ) / (p : ℝ) ^ k
          ≤ (2 : ℝ) ^ k * Real.log (p : ℝ) / (p : ℝ) ^ k :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc hlog_nn) (pow_nonneg (Nat.cast_nonneg p) k)
        _ = Real.log (p : ℝ) * ((2 : ℝ) ^ k / (p : ℝ) ^ k) := by ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    have hgeom : (∑ k ∈ Finset.Icc 2 K, ((2 : ℝ) / (p : ℝ)) ^ k) ≤ 12 / ((p : ℝ) ^ 2) := by
      by_cases hK2 : K < 2
      · have hemp : Finset.Icc 2 K = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hemp, Finset.sum_empty]; positivity
      · have hK_ge : 2 ≤ K := by omega
        have hrew : (∑ k ∈ Finset.Icc 2 K, ((2 : ℝ) / (p : ℝ)) ^ k) =
            ((2 : ℝ) / (p : ℝ)) ^ 2 * ∑ j ∈ Finset.range (K - 1), ((2 : ℝ) / (p : ℝ)) ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun k _ => k - 2) ?_ ?_ ?_ ?_
          · intro k hk; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk; exact Finset.mem_range.mpr (by omega)
          · intro k₁ h1 k₂ h2 heq
            have := (Finset.mem_Icc.mp h1).1; have := (Finset.mem_Icc.mp h2).1; omega
          · intro j hj; refine ⟨j + 2, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩
          · intro k hk
            have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
            rw [← pow_add, Nat.add_sub_cancel' hk2]
        rw [hrew]
        have hr_lt : (2 : ℝ) / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
        have hr_le : (2 : ℝ) / (p : ℝ) ≤ 2 / 3 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        have hg_sum : (∑ j ∈ Finset.range (K - 1), ((2 : ℝ) / (p : ℝ)) ^ j) ≤ 3 := by
          rw [geom_sum_eq hr_lt.ne]
          have hrew2 : (((2 : ℝ) / (p : ℝ)) ^ (K - 1) - 1) / ((2 : ℝ) / (p : ℝ) - 1) =
              (1 - ((2 : ℝ) / (p : ℝ)) ^ (K - 1)) / (1 - (2 : ℝ) / (p : ℝ)) := by
            rw [← neg_div_neg_eq]; congr 1 <;> ring
          rw [hrew2, div_le_iff₀ (by linarith)]
          nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 / (p : ℝ) by positivity) (K - 1)]
        calc
          ((2 : ℝ) / (p : ℝ)) ^ 2 * ∑ j ∈ Finset.range (K - 1), ((2 : ℝ) / (p : ℝ)) ^ j
            ≤ ((2 : ℝ) / (p : ℝ)) ^ 2 * 3 := mul_le_mul_of_nonneg_left hg_sum (by positivity)
          _ = 12 / ((p : ℝ) ^ 2) := by ring
    calc
      Real.log (p : ℝ) * ∑ k ∈ Finset.Icc 2 K, ((2 : ℝ) / (p : ℝ)) ^ k
        ≤ Real.log (p : ℝ) * (12 / ((p : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left hgeom hlog_nn
      _ = 12 * Real.log (p : ℝ) / ((p : ℝ) ^ 2) := by ring
  refine (Finset.sum_le_sum hinner).trans ?_
  -- Dyadic decomposition of ∑_{3 ≤ p ≤ N} 12 log p / p^2 ≤ 96
  let J : ℕ := Nat.log 2 N + 1
  have hdyad_sub : P_odd ⊆ (Finset.range J).biUnion (fun j => (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime) := by
    intro p hp
    obtain ⟨hI, hpp, _⟩ := Finset.mem_filter.mp hp
    have hpN : p ≤ N := (Finset.mem_Icc.mp hI).2
    have hj_lt : Nat.log 2 p < J := Nat.lt_succ_of_le (Nat.log_mono_right hpN)
    refine Finset.mem_biUnion.mpr ⟨Nat.log 2 p, Finset.mem_range.mpr hj_lt,
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.pow_log_le_self 2 hpp.ne_zero,
        Nat.lt_pow_succ_log_self (by norm_num) p⟩, hpp⟩⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hdyad_sub (fun p hp _ => by
    have hpp : Nat.Prime p := by
      obtain ⟨_, _, hmem⟩ := Finset.mem_biUnion.mp hp
      exact (Finset.mem_filter.mp hmem).2
    have : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    positivity)).trans ?_
  refine (sum_biUnion_le_of_nonneg (f := fun (p : ℕ) => 12 * Real.log (p : ℝ) / ((p : ℝ) ^ 2))
    (fun (p : ℕ) => by
      rcases Nat.eq_zero_or_pos p with rfl | hp1
      · simp
      · have : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp1); positivity)).trans ?_
  have hblock : ∀ j ∈ Finset.range J,
      (∑ p ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime,
        12 * Real.log (p : ℝ) / ((p : ℝ) ^ 2)) ≤ 48 * ((1 / 2 : ℝ) ^ j) := by
    intro j _
    have hterm : ∀ p ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime,
        12 * Real.log (p : ℝ) / ((p : ℝ) ^ 2) ≤ (12 / (((2 ^ j : ℕ) : ℝ) ^ 2)) * Real.log (p : ℝ) := by
      intro p hp
      obtain ⟨hI, hpp⟩ := Finset.mem_filter.mp hp
      have hlo : ((2 ^ j : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hI).1
      have h2pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
      have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_left (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12) hlog_nn)
        (by positivity) (pow_le_pow_left₀ h2pos.le hlo 2)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    have hsub_p : (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime ⊆
        (Finset.Icc 2 (2 ^ (j + 1))).filter Nat.Prime := fun p hp => by
      obtain ⟨hI, hpp⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.two_le, (Finset.mem_Ico.mp hI).2.le⟩, hpp⟩
    have hsum_p := (Finset.sum_le_sum_of_subset_of_nonneg hsub_p
      (fun p hp _ => Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le))).trans
      (sum_log_primes_le (2 ^ (j + 1)))
    calc
      (12 / (((2 ^ j : ℕ) : ℝ) ^ 2)) * _ ≤ (12 / (((2 ^ j : ℕ) : ℝ) ^ 2)) * (2 * ((2 ^ (j + 1) : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_p (by positivity)
      _ = 48 * ((1 / 2 : ℝ) ^ j) := by
        push_cast; rw [pow_succ, one_div_pow]; field_simp; ring
  refine (Finset.sum_le_sum hblock).trans ?_
  rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  have hrew : ((1 / 2 : ℝ) ^ J - 1) / ((1 / 2 : ℝ) - 1) = 2 * (1 - (1 / 2 : ℝ) ^ J) := by ring
  rw [hrew]
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) J]

/-! ## Section 2: Dirichlet Series `dirSeries`, Product Identity & Euler Product Bound -/

/-- Dirichlet series term `a n * exp(-s * log n)` for `n ≥ 1`, `0` for `n = 0`. -/
def dirTerm (a : ℕ → ℂ) (s : ℂ) (n : ℕ) : ℂ :=
  if 1 ≤ n then a n * Complex.exp (-s * (Real.log (n : ℝ) : ℂ)) else 0

/-- Dirichlet series `∑' n, dirTerm a s n`. -/
def dirSeries (a : ℕ → ℂ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, dirTerm a s n

lemma norm_cexp_neg_mul_log {s : ℂ} {n : ℕ} (hn : 1 ≤ n) :
    ‖Complex.exp (-s * (Real.log (n : ℝ) : ℂ))‖ = (n : ℝ) ^ (-s.re) := by
  rw [Complex.norm_exp, Real.rpow_def_of_pos (by exact_mod_cast (by omega : 0 < n))]
  congr 1
  simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  ring

lemma norm_dirTerm (a : ℕ → ℂ) (s : ℂ) (n : ℕ) :
    ‖dirTerm a s n‖ = if 1 ≤ n then ‖a n‖ * (n : ℝ) ^ (-s.re) else 0 := by
  unfold dirTerm
  split_ifs with h
  · rw [norm_mul, norm_cexp_neg_mul_log h]
  · simp

lemma dirTerm_mul_cexp {s : ℂ} {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Complex.exp (-s * (Real.log ((a * b : ℕ) : ℝ) : ℂ)) =
      Complex.exp (-s * (Real.log (a : ℝ) : ℂ)) * Complex.exp (-s * (Real.log (b : ℝ) : ℂ)) := by
  rw [← Complex.exp_add, Nat.cast_mul, Real.log_mul (by exact_mod_cast (by omega : a ≠ 0))
    (by exact_mod_cast (by omega : b ≠ 0))]
  congr 1; push_cast; ring

lemma dirTerm_one (a : ℕ → ℂ) (s : ℂ) : dirTerm a s 1 = a 1 := by
  simp [dirTerm]

/-- Elementary geometric denominator lower bound: for `0 < δ ≤ 1`, `1 - 2^(-δ) ≥ δ / 3`. -/
lemma one_sub_two_rpow_neg_ge {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    δ / 3 ≤ 1 - (2 : ℝ) ^ (-δ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 ≤ 1 := by
    have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    simpa [Real.log_exp] using Real.log_le_log (by norm_num) this
  set y : ℝ := δ * Real.log 2
  have hy0 : 0 < y := mul_pos hδ0 hlog2_pos
  have hy1 : y ≤ 1 := by nlinarith
  have hexp : Real.exp (-y) ≤ 1 - y / 2 := by
    have h1 : 1 + y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
    rw [Real.exp_neg]
    have hinv : (Real.exp y)⁻¹ ≤ (1 + y)⁻¹ := inv_anti₀ (by linarith) h1
    refine hinv.trans ?_
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
  have h2eq : (2 : ℝ) ^ (-δ) = Real.exp (-y) := by
    rw [Real.rpow_def_of_pos (by norm_num)]; congr 1; dsimp [y]; ring
  rw [h2eq]
  nlinarith

/-- Dyadic-block summability criterion: if `∑_{n=1}^N b n ≤ C * N` with `b n ≥ 0`, then
`∑' n, (if 1 ≤ n then b n * n^(-σ) else 0)` is summable and `≤ 6 * C / (σ - 1)` for `1 < σ ≤ 2`. -/
lemma summable_and_tsum_le_of_linear_partial {b : ℕ → ℝ} (hb_nn : ∀ n, 0 ≤ b n)
    {C σ : ℝ} (hC : 0 ≤ C) (hσ1 : 1 < σ) (hσ2 : σ ≤ 2)
    (hpart : ∀ N : ℕ, (∑ n ∈ Finset.Icc 1 N, b n) ≤ C * (N : ℝ)) :
    Summable (fun n : ℕ => if 1 ≤ n then b n * (n : ℝ) ^ (-σ) else 0) ∧
      (∑' n : ℕ, if 1 ≤ n then b n * (n : ℝ) ^ (-σ) else 0) ≤ 6 * C / (σ - 1) := by
  let f : ℕ → ℝ := fun n => if 1 ≤ n then b n * (n : ℝ) ^ (-σ) else 0
  have hf_nn : ∀ n, 0 ≤ f n := fun n => by
    dsimp [f]; split_ifs
    · exact mul_nonneg (hb_nn n) (by positivity)
    · exact le_rfl
  have hfin_le : ∀ S : Finset ℕ, (∑ n ∈ S, f n) ≤ 6 * C / (σ - 1) := by
    intro S
    let N : ℕ := S.sup id
    let J : ℕ := Nat.log 2 (N + 1) + 1
    have hsub : S.filter (fun n => 1 ≤ n) ⊆ (Finset.range J).biUnion (fun j => Finset.Ico (2 ^ j) (2 ^ (j + 1))) := by
      intro n hn
      obtain ⟨hnS, hn1⟩ := Finset.mem_filter.mp hn
      have hnN : n ≤ N := Finset.le_sup (f := id) hnS
      have hj_lt : Nat.log 2 n < J := Nat.lt_succ_of_le (Nat.log_mono_right (by omega))
      exact Finset.mem_biUnion.mpr ⟨Nat.log 2 n, Finset.mem_range.mpr hj_lt,
        Finset.mem_Ico.mpr ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) n⟩⟩
    have heq_f : (∑ n ∈ S, f n) = ∑ n ∈ S.filter (fun n => 1 ≤ n), f n := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun n hnS hnot => ?_
      have h0 : ¬ 1 ≤ n := fun h1 => hnot (Finset.mem_filter.mpr ⟨hnS, h1⟩)
      simp [f, h0]
    rw [heq_f]
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hf_nn _)).trans ?_
    refine (sum_biUnion_le_of_nonneg hf_nn).trans ?_
    have hblock : ∀ j ∈ Finset.range J,
        (∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), f n) ≤ 2 * C * ((2 : ℝ) ^ (-(σ - 1))) ^ j := by
      intro j _
      have hterm : ∀ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
          f n ≤ b n * ((2 ^ j : ℕ) : ℝ) ^ (-σ) := by
        intro n hn
        obtain ⟨hlo, _⟩ := Finset.mem_Ico.mp hn
        have hn1 : 1 ≤ n := (Nat.one_le_pow j 2 (by norm_num)).trans hlo
        dsimp [f]; simp only [hn1, ↓reduceIte]
        refine mul_le_mul_of_nonneg_left ?_ (hb_nn n)
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast hlo) (by linarith)
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.sum_mul]
      have hsub_icc : Finset.Ico (2 ^ j) (2 ^ (j + 1)) ⊆ Finset.Icc 1 (2 ^ (j + 1)) := fun n hn => by
        obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hn
        exact Finset.mem_Icc.mpr ⟨(Nat.one_le_pow j 2 (by norm_num)).trans hlo, hhi.le⟩
      have hsum_b := (Finset.sum_le_sum_of_subset_of_nonneg hsub_icc (fun _ _ _ => hb_nn _)).trans
        (hpart (2 ^ (j + 1)))
      calc
        (∑ n ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), b n) * ((2 ^ j : ℕ) : ℝ) ^ (-σ)
          ≤ (C * ((2 ^ (j + 1) : ℕ) : ℝ)) * ((2 ^ j : ℕ) : ℝ) ^ (-σ) :=
            mul_le_mul_of_nonneg_right hsum_b (by positivity)
        _ = 2 * C * ((2 : ℝ) ^ (-(σ - 1))) ^ j := by
            push_cast
            rw [pow_succ, ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num),
              ← Real.rpow_natCast ((2 : ℝ) ^ (-(σ - 1))) j, ← Real.rpow_mul (by norm_num)]
            have hrew : (2 : ℝ) ^ ((j : ℝ)) * (2 : ℝ) ^ ((j : ℝ) * -σ) = (2 : ℝ) ^ (-(σ - 1) * (j : ℝ)) := by
              rw [← Real.rpow_add (by norm_num)]; congr 1; ring
            calc
              C * ((2 : ℝ) ^ (j : ℝ) * 2) * (2 : ℝ) ^ ((j : ℝ) * -σ)
                = 2 * C * ((2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ ((j : ℝ) * -σ)) := by ring
              _ = 2 * C * (2 : ℝ) ^ (-(σ - 1) * (j : ℝ)) := by rw [hrew]
    refine (Finset.sum_le_sum hblock).trans ?_
    rw [← Finset.mul_sum]
    have hr_lt : (2 : ℝ) ^ (-(σ - 1)) < 1 := by
      rw [Real.rpow_neg (by norm_num), inv_lt_one_iff₀]
      right; exact Real.one_lt_rpow (by norm_num) (by linarith)
    rw [geom_sum_eq hr_lt.ne]
    have hrew2 : (((2 : ℝ) ^ (-(σ - 1))) ^ J - 1) / ((2 : ℝ) ^ (-(σ - 1)) - 1) =
        (1 - ((2 : ℝ) ^ (-(σ - 1))) ^ J) / (1 - (2 : ℝ) ^ (-(σ - 1))) := by
      rw [← neg_div_neg_eq]; congr 1 <;> ring
    rw [hrew2]
    have hden_ge := one_sub_two_rpow_neg_ge (δ := σ - 1) (by linarith) (by linarith)
    have hden_pos : 0 < 1 - (2 : ℝ) ^ (-(σ - 1)) := by linarith
    have hfrac : (1 - ((2 : ℝ) ^ (-(σ - 1))) ^ J) / (1 - (2 : ℝ) ^ (-(σ - 1))) ≤ 3 / (σ - 1) := by
      have h1 : 1 - ((2 : ℝ) ^ (-(σ - 1))) ^ J ≤ 1 := by linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(σ - 1))) J]
      refine (div_le_div_of_nonneg_right h1 hden_pos.le).trans ?_
      rw [div_le_div_iff₀ hden_pos (by linarith)]; linarith
    calc
      2 * C * ((1 - ((2 : ℝ) ^ (-(σ - 1))) ^ J) / (1 - (2 : ℝ) ^ (-(σ - 1))))
        ≤ 2 * C * (3 / (σ - 1)) := mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = 6 * C / (σ - 1) := by ring
  have hsum : Summable f := summable_of_sum_le hf_nn hfin_le
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin_le⟩

lemma summable_dirTerm_bdd {a : ℕ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ B) {s : ℂ} (hs1 : 1 < s.re) (hs2 : s.re ≤ 2) :
    Summable (fun n => ‖dirTerm a s n‖) ∧
      (∑' n, ‖dirTerm a s n‖) ≤ 6 * B / (s.re - 1) := by
  have hlin := summable_and_tsum_le_of_linear_partial (b := fun n => ‖a n‖) (fun _ => norm_nonneg _)
    hB hs1 hs2 (fun N => by
      refine (Finset.sum_le_sum fun n hn => ha n (Finset.mem_Icc.mp hn).1).trans ?_
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm])
  simpa only [norm_dirTerm] using hlin

lemma summable_dirTerm_lambdaG {g : ℕ → ℂ}
    (hg : ∀ n : ℕ, 0 < n → ‖g n‖ ≤ 1)
    (hg2 : ∀ k : ℕ, 1 ≤ k → g (2 ^ k) = 0) {s : ℂ} (hs1 : 1 < s.re) (hs2 : s.re ≤ 2) :
    Summable (fun n => ‖dirTerm (lambdaG g) s n‖) ∧
      (∑' n, ‖dirTerm (lambdaG g) s n‖) ≤ 84 / (s.re - 1) := by
  have hlin := summable_and_tsum_le_of_linear_partial (b := fun n => ‖lambdaG g n‖)
    (fun _ => norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 14) hs1 hs2 (sum_norm_lambdaG_le hg hg2)
  have hmul : 6 * (14 : ℝ) / (s.re - 1) = 84 / (s.re - 1) := by ring
  rw [hmul] at hlin
  simpa only [norm_dirTerm] using hlin

lemma summable_dirTerm_log_mul {g : ℕ → ℂ}
    (hg : ∀ n : ℕ, 0 < n → ‖g n‖ ≤ 1) {s : ℂ} (hs1 : 1 < s.re) (hs2 : s.re ≤ 2) :
    Summable (fun n => ‖dirTerm (fun k => g k * (Real.log (k : ℝ) : ℂ)) s n‖) := by
  -- Use σ' = (1 + s.re) / 2 > 1 and log n ≤ C * n^((s.re - 1)/2)
  set δ : ℝ := (s.re - 1) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hσ'1 : 1 < 1 + δ := by dsimp [δ]; linarith
  have hσ'2 : 1 + δ ≤ 2 := by dsimp [δ]; linarith
  have hbase := (summable_dirTerm_bdd (a := fun _ => (1 : ℂ)) (B := 1) zero_le_one
    (fun _ _ => by simp) (s := ((1 + δ : ℝ) : ℂ)) (by simpa using hσ'1) (by simpa using hσ'2)).1
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (hbase.mul_left (1 / δ))
  simp only [norm_dirTerm, Complex.ofReal_re, norm_one, one_mul]
  split_ifs with hn
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    have hlog_le : Real.log (n : ℝ) ≤ (1 / δ) * (n : ℝ) ^ δ := by
      have h1 : δ * Real.log (n : ℝ) ≤ Real.exp (δ * Real.log (n : ℝ)) := by
        linarith [Real.add_one_le_exp (δ * Real.log (n : ℝ))]
      rw [show Real.exp (δ * Real.log (n : ℝ)) = (n : ℝ) ^ δ by
        rw [Real.rpow_def_of_pos hn_pos, mul_comm]] at h1
      rw [one_div_mul_eq_div, le_div_iff₀ hδ]; linarith
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog_nn]
    calc
      ‖g n‖ * Real.log (n : ℝ) * (n : ℝ) ^ (-s.re)
        ≤ 1 * ((1 / δ) * (n : ℝ) ^ δ) * (n : ℝ) ^ (-s.re) := by
          gcongr
          exact hg n (by omega)
      _ = 1 / δ * ((n : ℝ) ^ δ * (n : ℝ) ^ (-s.re)) := by ring
      _ = 1 / δ * (n : ℝ) ^ (-(1 + δ)) := by
          rw [← Real.rpow_add hn_pos]; congr 2; dsimp [δ]; ring
  · simp

/-- Partial-sum convergence helper for any summable series on `ℕ` vanishing at `0`. -/
private lemma tendsto_sum_Icc_tsum {α : Type*} [NormedAddCommGroup α] [CompleteSpace α]
    {f : ℕ → α} (hf : Summable f) (hf0 : f 0 = 0) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, f n) atTop (𝓝 (∑' n, f n)) := by
  have h1 := hf.hasSum.tendsto_sum_nat
  have heq : (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), f n) = fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, f n := by
    ext N
    have hsplit : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), hf0, zero_add]
  rw [← heq]
  exact h1.comp (tendsto_add_atTop_nat 1)

/-- **Exact Dirichlet product identity**: for 1-bounded multiplicative `g` (`g 1 = 1`, `g(2^k) = 0`)
and `1 < s.re ≤ 2`, `G₁(s) = L_g(s) * G(s)`. -/
theorem dirSeries_mul_lambdaG_eq {g : ℕ → ℂ}
    (hg : ∀ n : ℕ, 0 < n → ‖g n‖ ≤ 1)
    (hg_mul : ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → g (a * b) = g a * g b)
    (hg1 : g 1 = 1) (hg2 : ∀ k : ℕ, 1 ≤ k → g (2 ^ k) = 0)
    {s : ℂ} (hs1 : 1 < s.re) (hs2 : s.re ≤ 2) :
    dirSeries (fun n => g n * (Real.log (n : ℝ) : ℂ)) s =
      dirSeries (lambdaG g) s * dirSeries g s := by
  have hsumG_n := (summable_dirTerm_bdd zero_le_one (fun n hn => hg n (by omega)) hs1 hs2).1
  have hsumL_n := (summable_dirTerm_lambdaG hg hg2 hs1 hs2).1
  have hsumG1_n := summable_dirTerm_log_mul hg hs1 hs2
  have hsumG : Summable (dirTerm g s) := Summable.of_norm hsumG_n
  have hsumL : Summable (dirTerm (lambdaG g) s) := Summable.of_norm hsumL_n
  have hsumG1 : Summable (dirTerm (fun n => g n * (Real.log (n : ℝ) : ℂ)) s) := Summable.of_norm hsumG1_n
  have hT_L := tendsto_sum_Icc_tsum hsumL (by simp [dirTerm])
  have hT_G := tendsto_sum_Icc_tsum hsumG (by simp [dirTerm])
  have hT_G1 := tendsto_sum_Icc_tsum hsumG1 (by simp [dirTerm])
  have hT_prod := hT_L.mul hT_G
  -- Show difference between (∑_{d≤N} L_d)(∑_{m≤N} G_m) and ∑_{n≤N} G1_n tends to 0
  have hdiff : Tendsto (fun N : ℕ =>
      (∑ d ∈ Finset.Icc 1 N, dirTerm (lambdaG g) s d) * (∑ m ∈ Finset.Icc 1 N, dirTerm g s m) -
      ∑ n ∈ Finset.Icc 1 N, dirTerm (fun n => g n * (Real.log (n : ℝ) : ℂ)) s n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    -- Bound norm by tail sums past √N
    let tailL : ℕ → ℝ := fun N => (∑' d, ‖dirTerm (lambdaG g) s d‖) - ∑ d ∈ Finset.Icc 1 (Nat.sqrt N), ‖dirTerm (lambdaG g) s d‖
    let tailG : ℕ → ℝ := fun N => (∑' m, ‖dirTerm g s m‖) - ∑ m ∈ Finset.Icc 1 (Nat.sqrt N), ‖dirTerm g s m‖
    have hsqrt_top : Tendsto Nat.sqrt atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b; exact ⟨b * b, fun n hn => Nat.le_sqrt.mpr hn⟩
    have htailL_0 : Tendsto tailL atTop (𝓝 0) := by
      have h := (tendsto_sum_Icc_tsum hsumL_n (by simp [dirTerm])).comp hsqrt_top
      simpa [tailL, sub_self] using (tendsto_const_nhds (x := ∑' d, ‖dirTerm (lambdaG g) s d‖)).sub h
    have htailG_0 : Tendsto tailG atTop (𝓝 0) := by
      have h := (tendsto_sum_Icc_tsum hsumG_n (by simp [dirTerm])).comp hsqrt_top
      simpa [tailG, sub_self] using (tendsto_const_nhds (x := ∑' m, ‖dirTerm g s m‖)).sub h
    let bound : ℕ → ℝ := fun N =>
      tailL N * (∑' m, ‖dirTerm g s m‖) + (∑' d, ‖dirTerm (lambdaG g) s d‖) * tailG N
    have hbound_0 : Tendsto bound atTop (𝓝 0) := by
      have := (htailL_0.mul_const (∑' m, ‖dirTerm g s m‖)).add (htailG_0.const_mul (∑' d, ‖dirTerm (lambdaG g) s d‖))
      simpa [bound] using this
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) hbound_0
    -- Rewrite product of sums and match the d*m ≤ N part identically
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    let U := Finset.Icc 1 N ×ˢ Finset.Icc 1 N
    let U_le := U.filter (fun dm => dm.1 * dm.2 ≤ N)
    let U_gt := U.filter (fun dm => ¬ dm.1 * dm.2 ≤ N)
    have hsplit_U : (∑ dm ∈ U, dirTerm (lambdaG g) s dm.1 * dirTerm g s dm.2) =
        (∑ dm ∈ U_le, dirTerm (lambdaG g) s dm.1 * dirTerm g s dm.2) +
        (∑ dm ∈ U_gt, dirTerm (lambdaG g) s dm.1 * dirTerm g s dm.2) :=
      (Finset.sum_filter_add_sum_filter_not U (fun dm => dm.1 * dm.2 ≤ N) _).symm
    have hmatch : (∑ dm ∈ U_le, dirTerm (lambdaG g) s dm.1 * dirTerm g s dm.2) =
        ∑ n ∈ Finset.Icc 1 N, dirTerm (fun n => g n * (Real.log (n : ℝ) : ℂ)) s n := by
      have hmaps : ∀ dm ∈ U_le, dm.1 * dm.2 ∈ Finset.Icc 1 N := by
        intro dm hdm
        obtain ⟨hP, hle⟩ := Finset.mem_filter.mp hdm
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hP
        exact Finset.mem_Icc.mpr ⟨Nat.mul_pos (Finset.mem_Icc.mp h1).1 (Finset.mem_Icc.mp h2).1, hle⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
      have hfib : (∑ dm ∈ U_le.filter (fun dm => dm.1 * dm.2 = n),
            dirTerm (lambdaG g) s dm.1 * dirTerm g s dm.2) =
          ∑ d ∈ n.divisors, (lambdaG g d * g (n / d)) * Complex.exp (-s * (Real.log (n : ℝ) : ℂ)) := by
        refine Finset.sum_bij (fun dm _ => dm.1) ?_ ?_ ?_ ?_
        · intro dm hdm
          obtain ⟨hdm_le, hmul⟩ := Finset.mem_filter.mp hdm
          exact Nat.mem_divisors.mpr ⟨⟨dm.2, hmul.symm⟩, by omega⟩
        · intro x₁ h1 x₂ h2 heq
          have hm1 : x₁.1 * x₁.2 = n := (Finset.mem_filter.mp h1).2
          have hm2 : x₂.1 * x₂.2 = n := (Finset.mem_filter.mp h2).2
          have hpos1 : 0 < x₁.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1).1).1
          have h2eq : x₁.2 = x₂.2 := Nat.eq_of_mul_eq_mul_left hpos1 (hm1.trans (hm2.symm.trans (by rw [heq])))
          exact Prod.ext heq h2eq
        · intro d hd
          have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
          have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
          have hq_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdn) hd_pos
          have hdN : d ≤ N := (Nat.le_of_dvd (by omega) hdn).trans hnN
          have hqN : n / d ≤ N := (Nat.div_le_self n d).trans hnN
          refine ⟨(d, n / d), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hdN⟩, Finset.mem_Icc.mpr ⟨hq_pos, hqN⟩⟩,
             by rw [Nat.mul_div_cancel' hdn]; exact hnN⟩, Nat.mul_div_cancel' hdn⟩, rfl⟩
        · intro dm hdm
          obtain ⟨hdm_le, hmul⟩ := Finset.mem_filter.mp hdm
          obtain ⟨h1, h2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hdm_le).1
          have hd1 : 1 ≤ dm.1 := (Finset.mem_Icc.mp h1).1
          have hm1 : 1 ≤ dm.2 := (Finset.mem_Icc.mp h2).1
          have hq : n / dm.1 = dm.2 := by rw [← hmul, Nat.mul_div_cancel_left _ (by omega)]
          rw [hq]
          unfold dirTerm
          simp only [hd1, hm1, ↓reduceIte]
          rw [← hmul, dirTerm_mul_cexp hd1 hm1]
          ring
      rw [hfib, ← Finset.sum_mul, sum_divisors_lambdaG_mul hg_mul hg1 hn1]
      simp [dirTerm, hn1]
    rw [hsplit_U, hmatch, add_sub_cancel_left]
    -- Bound ∑_{dm ∈ U_gt} ‖L(d) G(m)‖
    refine (norm_sum_le _ _).trans ?_
    simp_rw [norm_mul]
    let A_big := Finset.Ioc (Nat.sqrt N) N
    have hsub_gt : U_gt ⊆ (A_big ×ˢ Finset.Icc 1 N) ∪ (Finset.Icc 1 N ×ˢ A_big) := by
      intro dm hdm
      obtain ⟨hP, hgt⟩ := Finset.mem_filter.mp hdm
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hP
      by_cases hd : Nat.sqrt N < dm.1
      · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_Ioc.mpr ⟨hd, (Finset.mem_Icc.mp h1).2⟩, h2⟩)
      · have hm : Nat.sqrt N < dm.2 := by
          by_contra hmle
          have hmul : dm.1 * dm.2 ≤ Nat.sqrt N * Nat.sqrt N := Nat.mul_le_mul (by omega) (by omega)
          have hsq := Nat.sqrt_le N
          omega
        exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨h1, Finset.mem_Ioc.mpr ⟨hm, (Finset.mem_Icc.mp h2).2⟩⟩)
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_gt (fun _ _ _ => by positivity)).trans ?_
    refine (sum_union_le_of_nonneg (fun _ => by positivity)).trans ?_
    simp only [Finset.sum_product, ← Finset.sum_mul_sum]
    have hA_L : (∑ d ∈ A_big, ‖dirTerm (lambdaG g) s d‖) ≤ tailL N := by
      have hdisj : Disjoint (Finset.Icc 1 (Nat.sqrt N)) A_big := by
        rw [Finset.disjoint_left]; intro d h1 h2
        have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
      have hle_tsum := hsumL_n.sum_le_tsum (Finset.Icc 1 (Nat.sqrt N) ∪ A_big) (fun _ _ => norm_nonneg _)
      rw [Finset.sum_union hdisj] at hle_tsum
      dsimp [tailL]; linarith
    have hA_G : (∑ m ∈ A_big, ‖dirTerm g s m‖) ≤ tailG N := by
      have hdisj : Disjoint (Finset.Icc 1 (Nat.sqrt N)) A_big := by
        rw [Finset.disjoint_left]; intro m h1 h2
        have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
      have hle_tsum := hsumG_n.sum_le_tsum (Finset.Icc 1 (Nat.sqrt N) ∪ A_big) (fun _ _ => norm_nonneg _)
      rw [Finset.sum_union hdisj] at hle_tsum
      dsimp [tailG]; linarith
    have hfull_G : (∑ m ∈ Finset.Icc 1 N, ‖dirTerm g s m‖) ≤ ∑' m, ‖dirTerm g s m‖ :=
      hsumG_n.sum_le_tsum _ (fun _ _ => norm_nonneg _)
    have hfull_L : (∑ d ∈ Finset.Icc 1 N, ‖dirTerm (lambdaG g) s d‖) ≤ ∑' d, ‖dirTerm (lambdaG g) s d‖ :=
      hsumL_n.sum_le_tsum _ (fun _ _ => norm_nonneg _)
    have h1 := mul_le_mul hA_L hfull_G (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (by linarith [Finset.sum_nonneg (s := A_big) (f := fun d => ‖dirTerm (lambdaG g) s d‖) (fun _ _ => norm_nonneg _)])
    have h2 := mul_le_mul hfull_L hA_G (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (tsum_nonneg fun _ => norm_nonneg _)
    dsimp [bound]; linarith
  have hT_sub := hT_prod.sub hT_G1
  have hzero : dirSeries (lambdaG g) s * dirSeries g s -
      dirSeries (fun n => g n * (Real.log (n : ℝ) : ℂ)) s = 0 :=
    tendsto_nhds_unique hT_sub hdiff
  exact (sub_eq_zero.mp hzero).symm

/-- Finite Euler product expansion: for multiplicative `g` (`g 1 = 1`), finite set of primes `S`, and `K ≥ 1`,
`∏_{p ∈ S} (∑_{k=0}^K dirTerm g s (p^k)) = ∑_{n ∈ smoothSet} dirTerm g s n`. -/
private lemma prod_local_euler_eq_sum {g : ℕ → ℂ}
    (hg_mul : ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → g (a * b) = g a * g b)
    (hg1 : g 1 = 1) (s : ℂ) (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (K : ℕ) :
    (∏ p ∈ S, ∑ k ∈ Finset.range (K + 1), dirTerm g s (p ^ k)) =
      ∑ n ∈ (Finset.Icc 1 (∏ p ∈ S, p ^ K)).filter (fun n => n.primeFactors ⊆ S ∧ ∀ p ∈ S, n.factorization p ≤ K),
        dirTerm g s n := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    have hset : (Finset.Icc 1 1).filter (fun n => n.primeFactors ⊆ ∅ ∧ ∀ p ∈ (∅ : Finset ℕ), n.factorization p ≤ K) = {1} := by
      ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨h1, h2⟩, _⟩; omega
      · rintro rfl; simp
    rw [hset, Finset.sum_singleton, dirTerm_one, hg1]
  | insert q s' hq ih =>
    have hqp : Nat.Prime q := hS q (Finset.mem_insert_self q s')
    have hs'p : ∀ p ∈ s', Nat.Prime p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert hq, ih hs'p, Finset.sum_mul_sum, ← Finset.sum_product']
    let B := (Finset.Icc 1 (∏ p ∈ s', p ^ K)).filter (fun m => m.primeFactors ⊆ s' ∧ ∀ p ∈ s', m.factorization p ≤ K)
    let T := (Finset.Icc 1 (∏ p ∈ insert q s', p ^ K)).filter
      (fun n => n.primeFactors ⊆ insert q s' ∧ ∀ p ∈ insert q s', n.factorization p ≤ K)
    refine Finset.sum_bij (fun km _ => q ^ km.1 * km.2) ?_ ?_ ?_ ?_
    · intro km hkm
      obtain ⟨hk, hm⟩ := Finset.mem_product.mp hkm
      have hk_le : km.1 ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      obtain ⟨hmI, hmpf, hmfac⟩ := Finset.mem_filter.mp hm
      obtain ⟨hm1, hmhi⟩ := Finset.mem_Icc.mp hmI
      have hq_not_dvd : ¬ q ∣ km.2 := fun hd =>
        hq (hmpf (Nat.mem_primeFactors.mpr ⟨hqp, hd, by omega⟩))
      have hcop : Nat.Coprime (q ^ km.1) km.2 := (hqp.coprime_iff_not_dvd.mpr hq_not_dvd).pow_left _
      have hpos : 1 ≤ q ^ km.1 * km.2 := Nat.mul_pos (pow_pos hqp.pos _) (by omega)
      have hhi : q ^ km.1 * km.2 ≤ ∏ p ∈ insert q s', p ^ K := by
        rw [Finset.prod_insert hq]
        exact Nat.mul_le_mul (Nat.pow_le_pow_right hqp.pos hk_le) hmhi
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hhi⟩, ?_, ?_⟩
      · intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpd : p ∣ q ^ km.1 * km.2 := Nat.dvd_of_mem_primeFactors hp
        rcases hpp.dvd_mul.mp hpd with hd1 | hd2
        · have heq : p = q := (Nat.prime_dvd_prime_iff_eq hpp hqp).mp (hpp.dvd_of_dvd_pow hd1)
          exact heq ▸ Finset.mem_insert_self q s'
        · exact Finset.mem_insert_of_mem (hmpf (Nat.mem_primeFactors.mpr ⟨hpp, hd2, by omega⟩))
      · intro p hp
        rw [Nat.factorization_mul (pow_pos hqp.pos _).ne' (by omega), Finsupp.add_apply]
        rcases Finset.mem_insert.mp hp with hpq | hps'
        · rw [hpq]
          have hm0 : km.2.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hq_not_dvd
          rw [hm0, add_zero, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
            hqp.factorization_self, mul_one]; exact hk_le
        · have hne : p ≠ q := fun heq => hq (heq ▸ hps')
          have hq0 : (q ^ km.1).factorization p = 0 := by
            rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
              Nat.factorization_eq_zero_of_not_dvd (fun hd => hne ((Nat.prime_dvd_prime_iff_eq (hs'p p hps') hqp).mp hd)),
              mul_zero]
          rw [hq0, zero_add]; exact hmfac p hps'
    · intro x₁ h1 x₂ h2 heq
      obtain ⟨hk1, hm1⟩ := Finset.mem_product.mp h1
      obtain ⟨hk2, hm2⟩ := Finset.mem_product.mp h2
      have h1_pos : 0 < x₁.2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm1).1).1
      have h2_pos : 0 < x₂.2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm2).1).1
      have hqnd1 : ¬ q ∣ x₁.2 := fun hd => hq ((Finset.mem_filter.mp hm1).2.1 (Nat.mem_primeFactors.mpr ⟨hqp, hd, by omega⟩))
      have hqnd2 : ¬ q ∣ x₂.2 := fun hd => hq ((Finset.mem_filter.mp hm2).2.1 (Nat.mem_primeFactors.mpr ⟨hqp, hd, by omega⟩))
      have hk_eq : x₁.1 = x₂.1 := by
        have h := congrArg (fun n => n.factorization q) heq
        rw [Nat.factorization_mul (pow_pos hqp.pos _).ne' h1_pos.ne',
          Nat.factorization_mul (pow_pos hqp.pos _).ne' h2_pos.ne',
          Finsupp.add_apply, Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hqnd1, Nat.factorization_eq_zero_of_not_dvd hqnd2, add_zero, add_zero,
          Nat.factorization_pow, Nat.factorization_pow,
          Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
          hqp.factorization_self, mul_one, mul_one] at h
        exact h
      have hm_eq : x₁.2 = x₂.2 := by
        rw [hk_eq] at heq
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hqp.pos _) heq
      exact Prod.ext hk_eq hm_eq
    · intro n hn
      obtain ⟨hI, hpf, hfac⟩ := Finset.mem_filter.mp hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hI).1
      have hn0 : n ≠ 0 := by omega
      set k : ℕ := n.factorization q
      set m : ℕ := n / q ^ k
      have hpow_dvd : q ^ k ∣ n := Nat.ordProj_dvd n q
      have hmul_eq : q ^ k * m = n := Nat.mul_div_cancel' hpow_dvd
      have hk_le : k ≤ K := hfac q (Finset.mem_insert_self q s')
      have hm_pos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h0 | hpos
        · rw [h0, mul_zero] at hmul_eq; omega
        · exact hpos
      have hm_pf : m.primeFactors ⊆ s' := by
        intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
        have hpn : p ∣ n := hpd.trans (Nat.div_dvd_of_dvd hpow_dvd)
        rcases Finset.mem_insert.mp (hpf (Nat.mem_primeFactors.mpr ⟨hpp, hpn, hn0⟩)) with rfl | hps'
        · exact absurd hpd (Nat.not_dvd_ordCompl hqp hn0)
        · exact hps'
      have hm_fac : ∀ p ∈ s', m.factorization p ≤ K := fun p hps' => by
        have hle : m.factorization p ≤ n.factorization p :=
          (Nat.factorization_le_iff_dvd hm_pos.ne' hn0).mpr (Nat.div_dvd_of_dvd hpow_dvd) p
        exact hle.trans (hfac p (Finset.mem_insert_of_mem hps'))
      have hm_hi : m ≤ ∏ p ∈ s', p ^ K := by
        have hprod_m : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m :=
          (Nat.prod_primeFactors_pow_factorization hm_pos.ne').symm
        rw [← hprod_m]
        calc
          ∏ p ∈ m.primeFactors, p ^ m.factorization p
            ≤ ∏ p ∈ m.primeFactors, p ^ K :=
              Finset.prod_le_prod fun p hp => Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (hm_fac p (hm_pf hp))
          _ ≤ ∏ p ∈ s', p ^ K :=
              Finset.prod_le_prod_of_subset_of_one_le hm_pf fun p hps' _ => Nat.one_le_pow K p (hs'p p hps').pos
      exact ⟨(k, m), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le),
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_hi⟩, hm_pf, hm_fac⟩⟩, hmul_eq⟩
    · intro km hkm
      obtain ⟨_, hm⟩ := Finset.mem_product.mp hkm
      have hm1 : 1 ≤ km.2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
      have hq_pos : 1 ≤ q ^ km.1 := pow_pos hqp.pos _
      have hmul_pos : 1 ≤ q ^ km.1 * km.2 := Nat.mul_pos hq_pos hm1
      have hqnd : ¬ q ∣ km.2 := fun hd =>
        hq ((Finset.mem_filter.mp hm).2.1 (Nat.mem_primeFactors.mpr ⟨hqp, hd, by omega⟩))
      have hcop : Nat.Coprime (q ^ km.1) km.2 := (hqp.coprime_iff_not_dvd.mpr hqnd).pow_left _
      unfold dirTerm
      simp only [hq_pos, hm1, hmul_pos, ↓reduceIte]
      rw [hg_mul _ _ hq_pos hm1 hcop, dirTerm_mul_cexp hq_pos hm1]
      ring

/-- **Euler product upper bound** for 1-bounded multiplicative `g` with `g 1 = 1` and `g(2^k) = 0`:
for all `1 < σ ≤ 3/2` and `t : ℝ`, setting `X := ⌊exp (1 / (σ - 1))⌋₊`,
`‖dirSeries g (σ + i t)‖ ≤ C_E / (σ - 1) * exp(-∑_{p ≤ X} (1 - Re(g p * exp(-i t log p))) / p)`. -/
theorem norm_dirSeries_le_euler_bound :
    ∃ C_E : ℝ, 0 < C_E ∧
      ∀ (g : ℕ → ℂ),
        (∀ n : ℕ, 0 < n → ‖g n‖ ≤ 1) →
        (∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → g (a * b) = g a * g b) →
        g 1 = 1 → (∀ k : ℕ, 1 ≤ k → g (2 ^ k) = 0) →
        ∀ (σ t : ℝ), 1 < σ → σ ≤ 3 / 2 →
          let X : ℕ := ⌊Real.exp (1 / (σ - 1))⌋₊
          ‖dirSeries g ((σ : ℂ) + Complex.I * (t : ℂ))‖ ≤
            (C_E / (σ - 1)) * Real.exp (-∑ p ∈ (Finset.Icc 2 X).filter Nat.Prime,
              (1 - (g p * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re) / (p : ℝ)) := by
  let C_exp : ℝ := 10 + (2 + 2 * mertensOneBound) + (meisselMertensConstant + 2 * mertensOneBound) + 72
  refine ⟨Real.exp C_exp, Real.exp_pos _, ?_⟩
  intro g hg hg_mul hg1 hg2 σ t hσ1 hσ32
  set s : ℂ := (σ : ℂ) + Complex.I * (t : ℂ)
  have hs_re : s.re = σ := by simp [s]
  have hσ2 : σ ≤ 2 := by linarith
  set X : ℕ := ⌊Real.exp (1 / (σ - 1))⌋₊
  -- Note exp(1/(σ-1)) ≥ exp(2) ≥ 4, so X ≥ 4
  have hexp_ge4 : (4 : ℝ) ≤ Real.exp (1 / (σ - 1)) := by
    have h2le : (2 : ℝ) ≤ 1 / (σ - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) he1 2
      _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ Real.exp (1 / (σ - 1)) := Real.exp_le_exp.mpr h2le
  have hX4 : 4 ≤ X := Nat.le_floor hexp_ge4
  have hXR_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_ge : 1 / (2 * (σ - 1)) ≤ Real.log (X : ℝ) := by
    have hX_gt : Real.exp (1 / (σ - 1)) / 2 ≤ (X : ℝ) := by
      have hlt : Real.exp (1 / (σ - 1)) < (X : ℝ) + 1 := Nat.lt_floor_add_one _
      have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
      linarith
    have hlog_div := Real.log_le_log (by positivity) hX_gt
    rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at hlog_div
    have hlog2_le : Real.log 2 ≤ 1 := by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      simpa [Real.log_exp] using Real.log_le_log (by norm_num) this
    have h1 : 1 / (2 * (σ - 1)) ≤ 1 / (σ - 1) - 1 := by
      have h2 : (2 : ℝ) ≤ 1 / (σ - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
      have : 1 / (2 * (σ - 1)) = (1 / (σ - 1)) / 2 := by field_simp [show σ - 1 ≠ 0 by linarith]
      linarith
    linarith
  have hlogX_le : Real.log (X : ℝ) ≤ 1 / (σ - 1) := by
    have hle : (X : ℝ) ≤ Real.exp (1 / (σ - 1)) := Nat.floor_le (Real.exp_pos _).le
    simpa [Real.log_exp] using Real.log_le_log hXR_pos hle
  -- Bound norm of finite Euler product for arbitrary N ≥ X
  let D_val : ℝ := ∑ p ∈ (Finset.Icc 2 X).filter Nat.Prime,
    (1 - (g p * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re) / (p : ℝ)
  have hfin_bound : ∀ N : ℕ, X ≤ N →
      ‖∏ p ∈ (Finset.Icc 2 N).filter Nat.Prime, ∑ k ∈ Finset.range (N + 1), dirTerm g s (p ^ k)‖ ≤
        (Real.exp C_exp / (σ - 1)) * Real.exp (-D_val) := by
    intro N hXN
    rw [norm_prod]
    let P_N := (Finset.Icc 2 N).filter Nat.Prime
    -- Bound each local factor ‖∑_{k=0}^N dirTerm g s (p^k)‖
    have hloc : ∀ p ∈ P_N,
        ‖∑ k ∈ Finset.range (N + 1), dirTerm g s (p ^ k)‖ ≤
          Real.exp ((g p * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re * (p : ℝ) ^ (-σ) +
            5 / ((p : ℝ) ^ 2)) := by
      intro p hp
      have hpp : Nat.Prime p := (Finset.mem_filter.mp hp).2
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
      by_cases hp2 : p = 2
      · subst hp2
        have hsum2 : (∑ k ∈ Finset.range (N + 1), dirTerm g s (2 ^ k)) = 1 := by
          have h0 : 0 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
          rw [Finset.sum_eq_single 0]
          · simp [dirTerm_one, hg1]
          · intro k _ hk0
            unfold dirTerm
            have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
            simp only [h1, ↓reduceIte, hg2 k (by omega), zero_mul]
          · intro h; exact absurd h0 h
        rw [hsum2, norm_one]
        have hg20 : g 2 = 0 := by simpa using hg2 1 le_rfl
        rw [hg20, zero_mul, Complex.zero_re, zero_mul, zero_add]
        exact Real.one_le_exp (by positivity)
      · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by have := hpp.two_le; exact_mod_cast (show 3 ≤ p by omega)
        have hN2 : 2 ≤ N + 1 := by omega
        -- Split range (N+1) into k=0, k=1, and k ∈ Icc 2 N
        have hsplit : (∑ k ∈ Finset.range (N + 1), dirTerm g s (p ^ k)) =
            1 + dirTerm g s p + ∑ k ∈ Finset.Icc 2 N, dirTerm g s (p ^ k) := by
          have hset : Finset.range (N + 1) = insert 0 (insert 1 (Finset.Icc 2 N)) := by
            ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
          rw [hset, Finset.sum_insert (by simp), Finset.sum_insert (by simp), pow_zero, dirTerm_one,
            hg1, pow_one, add_assoc]
        rw [hsplit]
        set z : ℂ := dirTerm g s p
        have hz_re : z.re = (g p * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re * (p : ℝ) ^ (-σ) := by
          dsimp only [z, dirTerm]
          have hp1 : 1 ≤ p := hpp.pos
          simp only [hp1, ↓reduceIte]
          have hexp_eq : Complex.exp (-s * (Real.log (p : ℝ) : ℂ)) =
              ((p : ℝ) ^ (-σ) : ℝ) * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ)) := by
            rw [Real.rpow_def_of_pos hp_pos, Complex.ofReal_exp, ← Complex.exp_add]
            congr 1; dsimp [s]; push_cast; ring
          rw [hexp_eq, show g p * (((p : ℝ) ^ (-σ) : ℝ) * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))) =
              (g p * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))) * (((p : ℝ) ^ (-σ) : ℝ) : ℂ) by ring]
          simp [Complex.mul_re]
        have hz_norm : ‖z‖ ≤ 1 / (p : ℝ) := by
          dsimp only [z]; rw [norm_dirTerm, hs_re]
          have hp1 : 1 ≤ p := hpp.pos
          simp only [hp1, ↓reduceIte]
          have hpow : (p : ℝ) ^ (-σ) ≤ (p : ℝ) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          rw [Real.rpow_neg_one, ← one_div] at hpow
          exact (mul_le_mul (hg p hpp.pos) hpow (by positivity) zero_le_one).trans_eq (one_mul _)
        have htail : ‖∑ k ∈ Finset.Icc 2 N, dirTerm g s (p ^ k)‖ ≤ 2 / ((p : ℝ) ^ 2) := by
          refine (norm_sum_le _ _).trans ?_
          have hterm : ∀ k ∈ Finset.Icc 2 N, ‖dirTerm g s (p ^ k)‖ ≤ ((1 : ℝ) / (p : ℝ)) ^ k := by
            intro k hk
            rw [norm_dirTerm, hs_re]
            have hpk1 : 1 ≤ p ^ k := Nat.one_le_pow k p hpp.pos
            simp only [hpk1, ↓reduceIte]
            have hpow : ((p ^ k : ℕ) : ℝ) ^ (-σ) ≤ ((1 : ℝ) / (p : ℝ)) ^ k := by
              have h1 : ((p ^ k : ℕ) : ℝ) ^ (-σ) ≤ ((p ^ k : ℕ) : ℝ) ^ (-1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (Nat.one_le_pow k p hpp.pos)) (by linarith)
              refine h1.trans_eq ?_
              rw [Real.rpow_neg_one, Nat.cast_pow, ← one_div, one_div_pow]
            exact (mul_le_mul (hg _ (pow_pos hpp.pos k)) hpow (by positivity) zero_le_one).trans_eq (one_mul _)
          refine (Finset.sum_le_sum hterm).trans ?_
          have hrew : (∑ k ∈ Finset.Icc 2 N, ((1 : ℝ) / (p : ℝ)) ^ k) =
              ((1 : ℝ) / (p : ℝ)) ^ 2 * ∑ j ∈ Finset.range (N - 1), ((1 : ℝ) / (p : ℝ)) ^ j := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun k _ => k - 2) ?_ ?_ ?_ ?_
            · intro k hk; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk; exact Finset.mem_range.mpr (by omega)
            · intro k₁ h1 k₂ h2 heq
              have := (Finset.mem_Icc.mp h1).1; have := (Finset.mem_Icc.mp h2).1; omega
            · intro j hj; refine ⟨j + 2, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩
            · intro k hk
              rw [← pow_add, Nat.add_sub_cancel' (Finset.mem_Icc.mp hk).1]
          rw [hrew]
          have hr_lt : (1 : ℝ) / (p : ℝ) < 1 := by rw [div_lt_one hp_pos]; linarith
          have hr_le : (1 : ℝ) / (p : ℝ) ≤ 1 / 3 := by rw [div_le_div_iff₀ hp_pos (by norm_num)]; linarith
          have hgs : (∑ j ∈ Finset.range (N - 1), ((1 : ℝ) / (p : ℝ)) ^ j) ≤ 2 := by
            rw [geom_sum_eq hr_lt.ne]
            have hrew2 : (((1 : ℝ) / (p : ℝ)) ^ (N - 1) - 1) / ((1 : ℝ) / (p : ℝ) - 1) =
                (1 - ((1 : ℝ) / (p : ℝ)) ^ (N - 1)) / (1 - (1 : ℝ) / (p : ℝ)) := by
              rw [← neg_div_neg_eq]; congr 1 <;> ring
            rw [hrew2, div_le_iff₀ (by linarith)]
            nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity) (N - 1)]
          calc
            ((1 : ℝ) / (p : ℝ)) ^ 2 * ∑ j ∈ Finset.range (N - 1), ((1 : ℝ) / (p : ℝ)) ^ j
              ≤ ((1 : ℝ) / (p : ℝ)) ^ 2 * 2 := mul_le_mul_of_nonneg_left hgs (by positivity)
            _ = 2 / ((p : ℝ) ^ 2) := by ring
        -- Bound ‖1 + z‖ ≤ exp(z.re + 1/(2 p^2)) and ‖1 + z‖ ≥ 1/2
        have h1z_ge : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) + z‖ := by
          have h1 : ‖(1 : ℂ)‖ - ‖z‖ ≤ ‖(1 : ℂ) + z‖ := by
            have htri := norm_add_le ((1 : ℂ) + z) (-z)
            rw [add_neg_cancel_right, norm_neg] at htri
            linarith
          have h2 : (1 : ℝ) / (p : ℝ) ≤ 1 / 3 := by rw [div_le_div_iff₀ hp_pos (by norm_num)]; linarith
          rw [norm_one] at h1; linarith
        have h1z_le : ‖(1 : ℂ) + z‖ ≤ Real.exp (z.re + 1 / (2 * (p : ℝ) ^ 2)) := by
          have hsq : ‖(1 : ℂ) + z‖ ^ 2 = 1 + 2 * z.re + ‖z‖ ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]
            simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
            rw [Complex.sq_norm, Complex.normSq_apply]; ring
          have hz2 : ‖z‖ ^ 2 ≤ 1 / ((p : ℝ) ^ 2) := by
            have := pow_le_pow_left₀ (norm_nonneg z) hz_norm 2
            rwa [div_pow, one_pow] at this
          have hsq_exp : ‖(1 : ℂ) + z‖ ^ 2 ≤ (Real.exp (z.re + 1 / (2 * (p : ℝ) ^ 2))) ^ 2 := by
            rw [← Real.exp_nat_mul]
            have harg : (2 : ℕ) * (z.re + 1 / (2 * (p : ℝ) ^ 2)) = 2 * z.re + 1 / ((p : ℝ) ^ 2) := by
              push_cast; field_simp [hp_pos.ne']
            rw [harg]
            linarith [Real.add_one_le_exp (2 * z.re + 1 / ((p : ℝ) ^ 2))]
          nlinarith [norm_nonneg ((1 : ℂ) + z), Real.exp_pos (z.re + 1 / (2 * (p : ℝ) ^ 2))]
        calc
          ‖(1 : ℂ) + z + ∑ k ∈ Finset.Icc 2 N, dirTerm g s (p ^ k)‖
            ≤ ‖(1 : ℂ) + z‖ + ‖∑ k ∈ Finset.Icc 2 N, dirTerm g s (p ^ k)‖ := norm_add_le _ _
          _ ≤ ‖(1 : ℂ) + z‖ + 2 / ((p : ℝ) ^ 2) := by linarith
          _ ≤ ‖(1 : ℂ) + z‖ * (1 + 4 / ((p : ℝ) ^ 2)) := by
              have h4 : 2 / ((p : ℝ) ^ 2) = (1 / 2 : ℝ) * (4 / ((p : ℝ) ^ 2)) := by ring
              have hnn : (0 : ℝ) ≤ 4 / ((p : ℝ) ^ 2) := by positivity
              nlinarith [h1z_ge, h4, hnn]
          _ ≤ Real.exp (z.re + 1 / (2 * (p : ℝ) ^ 2)) * Real.exp (4 / ((p : ℝ) ^ 2)) :=
              mul_le_mul h1z_le (by linarith [Real.add_one_le_exp (4 / ((p : ℝ) ^ 2))]) (by positivity) (Real.exp_pos _).le
          _ = Real.exp (z.re + 1 / (2 * (p : ℝ) ^ 2) + 4 / ((p : ℝ) ^ 2)) := (Real.exp_add _ _).symm
          _ ≤ Real.exp (z.re + 5 / ((p : ℝ) ^ 2)) := by
              refine Real.exp_le_exp.mpr ?_
              have h1 : 1 / (2 * (p : ℝ) ^ 2) ≤ 1 / ((p : ℝ) ^ 2) :=
                div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
              have h2 : 1 / ((p : ℝ) ^ 2) + 4 / ((p : ℝ) ^ 2) = 5 / ((p : ℝ) ^ 2) := by ring
              linarith
          _ = _ := by rw [hz_re]
    -- Product of local bounds
    have hprod_exp : (∏ p ∈ P_N, ‖∑ k ∈ Finset.range (N + 1), dirTerm g s (p ^ k)‖) ≤
        Real.exp (∑ p ∈ P_N,
          ((g p * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re * (p : ℝ) ^ (-σ) +
            5 / ((p : ℝ) ^ 2))) := by
      rw [Real.exp_sum]
      exact prod_le_prod_nonneg (fun _ _ => norm_nonneg _) hloc
    refine hprod_exp.trans ?_
    rw [Finset.sum_add_distrib]
    -- 1. Bound ∑_{p ∈ P_N} 5 / p^2 ≤ 10
    have hsum_sq : (∑ p ∈ P_N, 5 / ((p : ℝ) ^ 2)) ≤ 10 := by
      have hsub_n : P_N ⊆ Finset.Icc 2 N := Finset.filter_subset _ _
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_n (fun _ _ _ => by positivity)).trans ?_
      have htel : ∀ n ∈ Finset.Icc 2 N, 5 / ((n : ℝ) ^ 2) ≤ 10 * (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) := by
        intro n hn
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        have hdiff : 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) = 1 / (((n : ℝ) - 1) * (n : ℝ)) := by
          field_simp [show (n : ℝ) - 1 ≠ 0 by linarith, show (n : ℝ) ≠ 0 by linarith]; ring
        rw [hdiff]
        have h1 : 1 / ((n : ℝ) ^ 2) ≤ 1 / (((n : ℝ) - 1) * (n : ℝ)) :=
          div_le_div_of_nonneg_left zero_le_one (by nlinarith) (by nlinarith)
        have h5 : 5 / ((n : ℝ) ^ 2) = 5 * (1 / ((n : ℝ) ^ 2)) := by ring
        have hnn : (0 : ℝ) ≤ 1 / (((n : ℝ) - 1) * (n : ℝ)) := div_nonneg zero_le_one (by nlinarith)
        linarith
      refine (Finset.sum_le_sum htel).trans ?_
      rw [← Finset.mul_sum]
      have htele : (∑ n ∈ Finset.Icc 2 N, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ))) ≤ 1 := by
        have hind : ∀ M : ℕ, 1 ≤ M → (∑ n ∈ Finset.Icc 2 M, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ))) = 1 - 1 / (M : ℝ) := by
          intro M hM
          induction M with
          | zero => omega
          | succ k ih =>
            by_cases hk1 : k = 0
            · subst hk1; simp
            · have hsplit : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
                ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hsplit, Finset.sum_insert (by simp), ih (by omega)]
              push_cast; ring
        rw [hind N (by omega)]
        linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]
      linarith
    -- 2. Bound ∑_{p ∈ P_N} Re(g(p) p^{-it}) p^{-σ} ≤ log(1/(σ-1)) - D_val + C_rest
    let P_X := (Finset.Icc 2 X).filter Nat.Prime
    let P_hi := (Finset.Ioc X N).filter Nat.Prime
    have hPN_split : P_N = P_X ∪ P_hi := by
      ext p; simp only [P_N, P_X, P_hi, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        by_cases hle : p ≤ X
        · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
    have hdisj_P : Disjoint P_X P_hi := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1; omega
    have hre_split :
        (∑ p ∈ P_N, (g p * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re * (p : ℝ) ^ (-σ)) ≤
          Real.log (1 / (σ - 1)) - D_val +
            ((2 + 2 * mertensOneBound) + (meisselMertensConstant + 2 * mertensOneBound) + 72) := by
      rw [hPN_split, Finset.sum_union hdisj_P]
      -- On P_X: Re(...) * p^{-σ} = p^{-σ} - (1 - Re(...)) * p^{-σ}
      -- And (1 - Re(...)) * (1/p - p^{-σ}) ≤ 2 * (σ - 1) * log p / p
      have hlow_part :
          (∑ p ∈ P_X, (g p * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re * (p : ℝ) ^ (-σ)) ≤
            (∑ p ∈ P_X, (1 : ℝ) / (p : ℝ)) - D_val + (2 + 2 * mertensOneBound) := by
        have hterm : ∀ p ∈ P_X,
            (g p * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re * (p : ℝ) ^ (-σ) ≤
              (1 : ℝ) / (p : ℝ) -
                (1 - (g p * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re) / (p : ℝ) +
                2 * (σ - 1) * (Real.log (p : ℝ) / (p : ℝ)) := by
          intro p hp
          have hpp := (Finset.mem_filter.mp hp).2
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
          have h1m_nn : 0 ≤ 1 - (g p * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re := by
            have hnorm : ‖g p * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))‖ ≤ 1 := by
              rw [norm_mul, show -Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ) =
                ((-(t * Real.log (p : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I, mul_one]
              exact hg p hpp.pos
            linarith [Complex.re_le_norm (g p * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ)))]
          have h1m_le2 : 1 - (g p * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re ≤ 2 := by
            have hnorm : ‖g p * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))‖ ≤ 1 := by
              rw [norm_mul, show -Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ) =
                ((-(t * Real.log (p : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I, mul_one]
              exact hg p hpp.pos
            linarith [neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans hnorm)]
          have hdiff_pow : (1 : ℝ) / (p : ℝ) - (p : ℝ) ^ (-σ) ≤ (σ - 1) * (Real.log (p : ℝ) / (p : ℝ)) := by
            have h1 : (p : ℝ) ^ (-σ) = ((1 : ℝ) / (p : ℝ)) * Real.exp (-((σ - 1) * Real.log (p : ℝ))) := by
              rw [Real.rpow_def_of_pos hp_pos, one_div, ← Real.rpow_neg_one, Real.rpow_def_of_pos hp_pos, ← Real.exp_add]
              congr 1; ring
            rw [h1]
            have h2 : 1 - Real.exp (-((σ - 1) * Real.log (p : ℝ))) ≤ (σ - 1) * Real.log (p : ℝ) := by
              linarith [Real.add_one_le_exp (-((σ - 1) * Real.log (p : ℝ)))]
            have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity)
            linarith [show (1 : ℝ) / (p : ℝ) * ((σ - 1) * Real.log (p : ℝ)) = (σ - 1) * (Real.log (p : ℝ) / (p : ℝ)) by ring,
              show (1 : ℝ) / (p : ℝ) * (1 - Real.exp (-((σ - 1) * Real.log (p : ℝ)))) =
                1 / (p : ℝ) - 1 / (p : ℝ) * Real.exp (-((σ - 1) * Real.log (p : ℝ))) by ring]
          have hp_le : (p : ℝ) ^ (-σ) ≤ (1 : ℝ) / (p : ℝ) := by
            have := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpp.one_lt.le : (1 : ℝ) ≤ (p : ℝ)) (by linarith : -σ ≤ -1)
            rwa [Real.rpow_neg_one, ← one_div] at this
          set r := (g p * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re
          have halg : r * (p : ℝ) ^ (-σ) = (p : ℝ) ^ (-σ) - (1 - r) * (p : ℝ) ^ (-σ) := by ring
          have hsub_bd : (1 - r) * ((1 : ℝ) / (p : ℝ) - (p : ℝ) ^ (-σ)) ≤ 2 * (σ - 1) * (Real.log (p : ℝ) / (p : ℝ)) := by
            have h1 := mul_le_mul_of_nonneg_left hdiff_pow h1m_nn
            have h2 := mul_le_mul_of_nonneg_right h1m_le2 (show 0 ≤ (σ - 1) * (Real.log (p : ℝ) / (p : ℝ)) by
              have : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
              positivity)
            linarith
          have hdiv : (1 - r) / (p : ℝ) = (1 - r) * ((1 : ℝ) / (p : ℝ)) := by ring
          linarith
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have hm1 := sum_log_div_primes_le (by omega : 1 ≤ X)
        have hmul_m1 : 2 * (σ - 1) * (∑ p ∈ P_X, Real.log (p : ℝ) / (p : ℝ)) ≤ 2 + 2 * mertensOneBound := by
          have h1 := mul_le_mul_of_nonneg_left (hm1.trans (by linarith : Real.log (X : ℝ) + mertensOneBound ≤ 1 / (σ - 1) + mertensOneBound))
            (show (0 : ℝ) ≤ 2 * (σ - 1) by linarith)
          have h2 : 2 * (σ - 1) * (1 / (σ - 1) + mertensOneBound) = 2 + 2 * (σ - 1) * mertensOneBound := by
            field_simp [show σ - 1 ≠ 0 by linarith]
          have h3 : 2 * (σ - 1) * mertensOneBound ≤ 2 * mertensOneBound := by
            nlinarith [mertensOneBound_pos]
          linarith
        dsimp only [D_val]; linarith
      -- Mertens 2 on P_X
      have hm2_X : (∑ p ∈ P_X, (1 : ℝ) / (p : ℝ)) ≤
          Real.log (1 / (σ - 1)) + (meisselMertensConstant + 2 * mertensOneBound) := by
        have hm2 := sum_inv_primes_le (by omega : 2 ≤ X)
        have hlogX_ge1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by
          have h4 : (4 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX4
          have : Real.exp 1 ≤ (X : ℝ) := le_trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))) h4
          simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
        have h1 : Real.log (Real.log (X : ℝ)) ≤ Real.log (1 / (σ - 1)) :=
          Real.log_le_log (by linarith) hlogX_le
        have h2 : (2 * mertensOneBound) / Real.log (X : ℝ) ≤ 2 * mertensOneBound :=
          div_le_self (by linarith [mertensOneBound_pos]) hlogX_ge1
        linarith
      -- Tail P_hi: ∑_{X < p ≤ N} p^{-σ} ≤ 2 (σ-1) ∑_{n=1}^N Λ(n) n^{-σ} ≤ 72
      have hhi_part :
          (∑ p ∈ P_hi, (g p * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re * (p : ℝ) ^ (-σ)) ≤ 72 := by
        have hterm : ∀ p ∈ P_hi,
            (g p * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re * (p : ℝ) ^ (-σ) ≤
              2 * (σ - 1) * (ArithmeticFunction.vonMangoldt p * (p : ℝ) ^ (-σ)) := by
          intro p hp
          obtain ⟨hI, hpp⟩ := Finset.mem_filter.mp hp
          have hnorm : ‖g p * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))‖ ≤ 1 := by
            rw [norm_mul, show -Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ) =
              ((-(t * Real.log (p : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one]
            exact hg p hpp.pos
          have hre1 : (g p * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re ≤ 1 :=
            (Complex.re_le_norm _).trans hnorm
          have hlogp_ge : 1 / (2 * (σ - 1)) ≤ Real.log (p : ℝ) :=
            hlogX_ge.trans (Real.log_le_log hXR_pos (by exact_mod_cast (Finset.mem_Ioc.mp hI).1.le))
          have hvm : ArithmeticFunction.vonMangoldt p = Real.log (p : ℝ) :=
            ArithmeticFunction.vonMangoldt_apply_prime hpp
          have h1le : 1 ≤ 2 * (σ - 1) * Real.log (p : ℝ) := by
            rwa [div_le_iff₀ (by linarith : 0 < 2 * (σ - 1)), mul_comm] at hlogp_ge
          rw [hvm]
          calc
            _ ≤ 1 * (p : ℝ) ^ (-σ) := mul_le_mul_of_nonneg_right hre1 (by positivity)
            _ ≤ (2 * (σ - 1) * Real.log (p : ℝ)) * (p : ℝ) ^ (-σ) :=
                mul_le_mul_of_nonneg_right h1le (by positivity)
            _ = 2 * (σ - 1) * (Real.log (p : ℝ) * (p : ℝ) ^ (-σ)) := by ring
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [← Finset.mul_sum]
        have hlin_vm := summable_and_tsum_le_of_linear_partial
          (b := fun n => ArithmeticFunction.vonMangoldt n)
          (fun n => ArithmeticFunction.vonMangoldt_nonneg) (by norm_num : (0 : ℝ) ≤ 6) hσ1 hσ2
          sum_vonMangoldt_le
        have hsub_vm : (∑ p ∈ P_hi, ArithmeticFunction.vonMangoldt p * (p : ℝ) ^ (-σ)) ≤
            36 / (σ - 1) := by
          have h1 : (∑ p ∈ P_hi, ArithmeticFunction.vonMangoldt p * (p : ℝ) ^ (-σ)) =
              ∑ p ∈ P_hi, if 1 ≤ p then ArithmeticFunction.vonMangoldt p * (p : ℝ) ^ (-σ) else 0 :=
            Finset.sum_congr rfl fun p hp => by
              have hp1 : 1 ≤ p := (Finset.mem_filter.mp hp).2.pos
              simp only [hp1, ↓reduceIte]
          rw [h1]
          refine (hlin_vm.1.sum_le_tsum P_hi (fun n _ => by
            split_ifs
            · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
            · exact le_rfl)).trans ?_
          linarith [hlin_vm.2]
        have hmul := mul_le_mul_of_nonneg_left hsub_vm (show (0 : ℝ) ≤ 2 * (σ - 1) by linarith)
        have heq72 : 2 * (σ - 1) * (36 / (σ - 1)) = 72 := by field_simp [show σ - 1 ≠ 0 by linarith]; ring
        linarith
      linarith
    have hfin_arg :
        (∑ p ∈ P_N, (g p * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (p : ℝ) : ℂ))).re * (p : ℝ) ^ (-σ)) +
          (∑ p ∈ P_N, 5 / ((p : ℝ) ^ 2)) ≤ Real.log (1 / (σ - 1)) - D_val + C_exp := by
      dsimp only [C_exp]; linarith
    calc
      Real.exp _ ≤ Real.exp (Real.log (1 / (σ - 1)) - D_val + C_exp) := Real.exp_le_exp.mpr hfin_arg
      _ = Real.exp (Real.log (1 / (σ - 1))) * Real.exp C_exp * Real.exp (-D_val) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ = (Real.exp C_exp / (σ - 1)) * Real.exp (-D_val) := by
          rw [Real.exp_log (by positivity : 0 < 1 / (σ - 1))]; ring
  -- Pass N → ∞: finite Euler products converge to dirSeries g s!
  have hsumG_n := (summable_dirTerm_bdd zero_le_one (fun n hn => hg n (by omega)) (by rw [hs_re]; exact hσ1) (by rw [hs_re]; exact hσ2)).1
  have hsumG : Summable (dirTerm g s) := Summable.of_norm hsumG_n
  let P_seq : ℕ → ℂ := fun N =>
    ∏ p ∈ (Finset.Icc 2 N).filter Nat.Prime, ∑ k ∈ Finset.range (N + 1), dirTerm g s (p ^ k)
  have hconv : Tendsto P_seq atTop (𝓝 (dirSeries g s)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    let tailG : ℕ → ℝ := fun N => (∑' n, ‖dirTerm g s n‖) - ∑ n ∈ Finset.Icc 1 N, ‖dirTerm g s n‖
    have htail0 : Tendsto tailG atTop (𝓝 0) := by
      have h := tendsto_sum_Icc_tsum hsumG_n (by simp [dirTerm])
      simpa [tailG, sub_self] using (tendsto_const_nhds (x := ∑' n, ‖dirTerm g s n‖)).sub h
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) (by simpa using htail0.const_mul (2 : ℝ))
    have hP_eq := prod_local_euler_eq_sum hg_mul hg1 s ((Finset.Icc 2 N).filter Nat.Prime)
      (fun p hp => (Finset.mem_filter.mp hp).2) N
    let S_N := (Finset.Icc 1 (∏ p ∈ (Finset.Icc 2 N).filter Nat.Prime, p ^ N)).filter
      (fun n => n.primeFactors ⊆ (Finset.Icc 2 N).filter Nat.Prime ∧
        ∀ p ∈ (Finset.Icc 2 N).filter Nat.Prime, n.factorization p ≤ N)
    have hIcc_sub : Finset.Icc 1 N ⊆ S_N := by
      intro n hn
      obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
      have hn0 : n ≠ 0 := by omega
      have hpf_sub : n.primeFactors ⊆ (Finset.Icc 2 N).filter Nat.Prime := fun p hp => by
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpN := (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans hnN
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.two_le, hpN⟩, hpp⟩
      have hfac_le : ∀ p ∈ (Finset.Icc 2 N).filter Nat.Prime, n.factorization p ≤ N := fun p hp => by
        have hpp := (Finset.mem_filter.mp hp).2
        have h1 : n.factorization p < p ^ n.factorization p := Nat.lt_pow_self hpp.one_lt
        have h2 : p ^ n.factorization p ≤ n := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p)
        omega
      have hn_hi : n ≤ ∏ p ∈ (Finset.Icc 2 N).filter Nat.Prime, p ^ N := by
        have hprod_n : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
          (Nat.prod_primeFactors_pow_factorization hn0).symm
        rw [← hprod_n]
        calc
          ∏ p ∈ n.primeFactors, p ^ n.factorization p
            ≤ ∏ p ∈ n.primeFactors, p ^ N :=
              Finset.prod_le_prod fun p hp => Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (hfac_le p (hpf_sub hp))
          _ ≤ ∏ p ∈ (Finset.Icc 2 N).filter Nat.Prime, p ^ N :=
              Finset.prod_le_prod_of_subset_of_one_le hpf_sub fun p hp _ => Nat.one_le_pow N p (Finset.mem_filter.mp hp).2.pos
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hn_hi⟩, hpf_sub, hfac_le⟩
    -- ‖P_N - G‖ ≤ ‖P_N - ∑_{Icc 1 N}‖ + ‖∑_{Icc 1 N} - G‖ ≤ 2 * tailG N
    have hdiff1 : ‖P_seq N - ∑ n ∈ Finset.Icc 1 N, dirTerm g s n‖ ≤ tailG N := by
      dsimp only [P_seq]; rw [hP_eq]
      have hsub_sum : (∑ n ∈ S_N, dirTerm g s n) - ∑ n ∈ Finset.Icc 1 N, dirTerm g s n =
          ∑ n ∈ S_N \ Finset.Icc 1 N, dirTerm g s n := by
        rw [← Finset.sum_sdiff hIcc_sub]; ring
      rw [hsub_sum]
      refine (norm_sum_le _ _).trans ?_
      have hdisj : Disjoint (Finset.Icc 1 N) (S_N \ Finset.Icc 1 N) := disjoint_sdiff_self_right
      have hle := hsumG_n.sum_le_tsum (Finset.Icc 1 N ∪ (S_N \ Finset.Icc 1 N)) (fun _ _ => norm_nonneg _)
      rw [Finset.sum_union hdisj] at hle
      dsimp [tailG]; linarith
    have hdiff2 : ‖(∑ n ∈ Finset.Icc 1 N, dirTerm g s n) - dirSeries g s‖ ≤ tailG N := by
      have htsum_eq : dirSeries g s - ∑ n ∈ Finset.Icc 1 N, dirTerm g s n =
          ∑' n : ℕ, if n ∈ Finset.Icc 1 N then 0 else dirTerm g s n := by
        have hfin : Summable (fun n : ℕ => if n ∈ Finset.Icc 1 N then dirTerm g s n else 0) :=
          summable_of_ne_finset_zero (s := Finset.Icc 1 N) fun n hn => by simp [hn]
        have hsum_fin : (∑' n : ℕ, if n ∈ Finset.Icc 1 N then dirTerm g s n else 0) =
            ∑ n ∈ Finset.Icc 1 N, dirTerm g s n := by
          rw [tsum_eq_sum (s := Finset.Icc 1 N) (fun n hn => by simp [hn])]
          exact Finset.sum_congr rfl fun n hn => by simp [hn]
        rw [← hsum_fin]
        unfold dirSeries
        rw [← hsumG.tsum_sub hfin]
        congr 1; ext n; split_ifs <;> simp
      rw [norm_sub_rev, htsum_eq]
      have hsum_rem : Summable (fun n : ℕ => ‖if n ∈ Finset.Icc 1 N then (0 : ℂ) else dirTerm g s n‖) := by
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsumG_n
        split_ifs <;> simp [norm_nonneg]
      refine (norm_tsum_le_tsum_norm hsum_rem).trans ?_
      have hfin_n : Summable (fun n : ℕ => if n ∈ Finset.Icc 1 N then ‖dirTerm g s n‖ else 0) :=
        summable_of_ne_finset_zero (s := Finset.Icc 1 N) fun n hn => by simp [hn]
      have hsum_fin_n : (∑' n : ℕ, if n ∈ Finset.Icc 1 N then ‖dirTerm g s n‖ else 0) =
          ∑ n ∈ Finset.Icc 1 N, ‖dirTerm g s n‖ := by
        rw [tsum_eq_sum (s := Finset.Icc 1 N) (fun n hn => by simp [hn])]
        exact Finset.sum_congr rfl fun n hn => by simp [hn]
      dsimp only [tailG]
      rw [← hsum_fin_n, ← hsumG_n.tsum_sub hfin_n]
      exact le_of_eq (tsum_congr fun n => by split_ifs <;> simp)
    calc
      ‖P_seq N - dirSeries g s‖
        = ‖(P_seq N - ∑ n ∈ Finset.Icc 1 N, dirTerm g s n) + ((∑ n ∈ Finset.Icc 1 N, dirTerm g s n) - dirSeries g s)‖ := by ring_nf
      _ ≤ ‖P_seq N - ∑ n ∈ Finset.Icc 1 N, dirTerm g s n‖ + ‖(∑ n ∈ Finset.Icc 1 N, dirTerm g s n) - dirSeries g s‖ := norm_add_le _ _
      _ ≤ 2 * tailG N := by linarith
  exact le_of_tendsto hconv.norm (Filter.eventually_atTop.mpr ⟨X, fun N hN => hfin_bound N hN⟩)

end
end Conjectures.Goldbach.Ogp07.Mrt
