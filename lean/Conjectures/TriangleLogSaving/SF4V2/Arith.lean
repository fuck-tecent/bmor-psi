import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Conjectures.TriangleLogSaving.SF4V2

open Finset Real

noncomputable section

/-- Arithmetic weight `v(a, q)` in `SF4V2`. -/
def sf4V (a q : ℕ) : ℝ :=
  if 0 < q ∧ Squarefree q ∧ Nat.Coprime q a then ((q : ℝ) / (Nat.totient q : ℝ)) ^ 2 else 0

/-- Convolution coefficient `c(a, n)` in `SF4V2`. -/
def sf4C (a n : ℕ) : ℝ :=
  if n = 0 then 0 else
    ∏ p ∈ n.primeFactors, (-1 : ℝ) ^ (n.factorization p - 1) *
      ((if p ∣ a then 0 else ((p : ℝ) / ((p : ℝ) - 1)) ^ 2) - 1)

/-- Mean density `m(a)` in `SF4V2`. -/
def sf4M (a : ℕ) : ℝ := 6 / Real.pi ^ 2 * ∑' d : ℕ, sf4C a d / (d : ℝ)

/-- Real-valued Möbius function. -/
def sf4Mu (r : ℕ) : ℝ := (ArithmeticFunction.moebius r : ℝ)

/-- Complex exponential `exp(i x)`. -/
def sf4E (x : ℝ) : ℂ := Complex.exp (Complex.I * (x : ℂ))

/-- Fourier transform `F(x) = ∫ Φ(z) e(-2π z x) dz`. -/
def sf4F (Φ : ℝ → ℝ) (x : ℝ) : ℂ := ∫ z : ℝ, (Φ z : ℂ) * sf4E (-2 * Real.pi * z * x)

/-- Bandwidth `H(a, h, y) = a h / y^2`. -/
def sf4H (a : ℕ) (h y : ℝ) : ℝ := (a : ℝ) * h / y ^ 2

/-- Kernel `k(a, h, Y, y, q) = F((a Y / y - q) / H(a, h, y))`. -/
def sf4K (Φ : ℝ → ℝ) (a : ℕ) (h Y y q : ℝ) : ℂ :=
  sf4F Φ (((a : ℝ) * Y / y - q) / sf4H a h y)

/-- Single prime-factor value `f_p(a) = (if p ∣ a then 0 else (p/(p-1))^2) - 1`. -/
def sf4Factor (a p : ℕ) : ℝ :=
  (if p ∣ a then 0 else ((p : ℝ) / ((p : ℝ) - 1)) ^ 2) - 1

lemma sf4C_zero (a : ℕ) : sf4C a 0 = 0 := by simp [sf4C]

lemma sf4C_one (a : ℕ) : sf4C a 1 = 1 := by simp [sf4C]

lemma sf4V_zero (a : ℕ) : sf4V a 0 = 0 := by simp [sf4V]

lemma sf4V_one (a : ℕ) : sf4V a 1 = 1 := by simp [sf4V]

lemma sf4V_nonneg (a q : ℕ) : 0 ≤ sf4V a q := by
  unfold sf4V; split_ifs <;> positivity

lemma sf4V_le_sq (a q : ℕ) : sf4V a q ≤ (q : ℝ) ^ 2 := by
  unfold sf4V
  split_ifs with h
  · have hphi : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr h.1
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    have hdiv : (q : ℝ) / (Nat.totient q : ℝ) ≤ (q : ℝ) := div_le_self hq0 hphi
    exact pow_le_pow_left₀ (by positivity) hdiv 2
  · positivity

lemma sf4Mu_abs_le_one (r : ℕ) : |sf4Mu r| ≤ 1 := by
  unfold sf4Mu
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := r)

lemma sf4Mu_sq_eq_ite (r : ℕ) :
    (sf4Mu r) ^ 2 = if 0 < r ∧ Squarefree r then 1 else 0 := by
  unfold sf4Mu
  by_cases hr0 : r = 0
  · subst hr0; simp
  · have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
    by_cases hsf : Squarefree r
    · rw [ite_eq_left ⟨hrpos, hsf⟩, ArithmeticFunction.moebius_apply_of_squarefree hsf]
      push_cast
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    · rw [ite_eq_right (fun h => hsf h.2), ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]
      simp

lemma sf4Factor_abs_le_three {a p : ℕ} (hp : p.Prime) : |sf4Factor a p| ≤ 3 := by
  unfold sf4Factor
  split_ifs
  · norm_num
  · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have h1 : (1 : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 1) := by
      rw [one_le_div (by linarith)]; linarith
    have h2 : (p : ℝ) / ((p : ℝ) - 1) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hsq1 : (1 : ℝ) ≤ ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 := by nlinarith
    have hsq2 : ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 ≤ 4 := by nlinarith
    rw [abs_of_nonneg (by linarith)]; linarith

lemma sf4Factor_abs_le_four_div {a p : ℕ} (_hp : p.Prime) (hnd : ¬ p ∣ a) (hp3 : 3 ≤ p) :
    |sf4Factor a p| ≤ 4 / (p : ℝ) := by
  unfold sf4Factor
  rw [ite_eq_right hnd]
  have hp3R : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have heq : ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 - 1 = (2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2 := by
    field_simp [hp1.ne']; ring
  have hnum_nn : 0 ≤ (2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2 := div_nonneg (by linarith) (sq_nonneg _)
  rw [heq, abs_of_nonneg hnum_nn, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private lemma sf4_prod_le_prod {ι : Type*} [DecidableEq ι] {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hf' : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hfg' : ∀ i ∈ s, f i ≤ g i := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
      exact mul_le_mul (hfg a (Finset.mem_insert_self a s)) (ih hf' hfg')
        (Finset.prod_nonneg hf') (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

private lemma sf4_one_le_prod {ι : Type*} [DecidableEq ι] {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s, (1 : ℝ) ≤ f i) : (1 : ℝ) ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have h1 : (1 : ℝ) ≤ f a := hf a (Finset.mem_insert_self a s)
      have h2 : (1 : ℝ) ≤ ∏ i ∈ s, f i := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      nlinarith

lemma sf4C_prime_pow (a p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) :
    sf4C a (p ^ k) = (-1 : ℝ) ^ (k - 1) * sf4Factor a p := by
  unfold sf4C sf4Factor
  have hne : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  rw [ite_eq_right hne, Nat.primeFactors_pow p (by omega), hp.primeFactors, Finset.prod_singleton,
    hp.factorization_pow, Finsupp.single_eq_same]

lemma sf4C_mul_coprime (a : ℕ) {m n : ℕ} (hcop : Nat.Coprime m n) :
    sf4C a (m * n) = sf4C a m * sf4C a n := by
  by_cases hm : m = 0
  · subst hm; simp [sf4C]
  by_cases hn : n = 0
  · subst hn; simp [sf4C]
  have hmn : m * n ≠ 0 := mul_ne_zero hm hn
  unfold sf4C
  rw [ite_eq_right hmn, ite_eq_right hm, ite_eq_right hn,
    Nat.Coprime.primeFactors_mul hcop, Finset.prod_union hcop.disjoint_primeFactors]
  congr 1
  · refine Finset.prod_congr rfl (fun p hp => ?_)
    have hpn : ¬ p ∣ n := fun hdiv =>
      Finset.disjoint_left.mp hcop.disjoint_primeFactors hp (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hdiv, hn⟩)
    rw [Nat.factorization_mul hm hn, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpn, add_zero]
  · refine Finset.prod_congr rfl (fun p hp => ?_)
    have hpm : ¬ p ∣ m := fun hdiv =>
      Finset.disjoint_right.mp hcop.disjoint_primeFactors hp (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hdiv, hm⟩)
    rw [Nat.factorization_mul hm hn, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpm, zero_add]

lemma sf4C_abs_le_sq (a d : ℕ) : |sf4C a d| ≤ (d : ℝ) ^ 2 := by
  by_cases hd : d = 0
  · subst hd; simp [sf4C]
  unfold sf4C
  rw [ite_eq_right hd, Finset.abs_prod]
  have hprod : (∏ p ∈ d.primeFactors,
      |(-1 : ℝ) ^ (d.factorization p - 1) * ((if p ∣ a then 0 else ((p : ℝ) / ((p : ℝ) - 1)) ^ 2) - 1)|) ≤
      ∏ p ∈ d.primeFactors, (p : ℝ) ^ 2 := by
    refine sf4_prod_le_prod (fun _ _ => abs_nonneg _) (fun p hp => ?_)
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have h3 : |sf4Factor a p| ≤ 3 := sf4Factor_abs_le_three hpr
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    exact h3.trans (by nlinarith)
  have hrad : (∏ p ∈ d.primeFactors, p) ∣ d := Nat.prod_primeFactors_dvd d
  have hrad_le : (∏ p ∈ d.primeFactors, p) ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hrad
  have hradR : (∏ p ∈ d.primeFactors, (p : ℝ)) ≤ (d : ℝ) := by
    rw [← Nat.cast_prod]; exact_mod_cast hrad_le
  calc (∏ p ∈ d.primeFactors,
        |(-1 : ℝ) ^ (d.factorization p - 1) * ((if p ∣ a then 0 else ((p : ℝ) / ((p : ℝ) - 1)) ^ 2) - 1)|)
      ≤ ∏ p ∈ d.primeFactors, (p : ℝ) ^ 2 := hprod
    _ = (∏ p ∈ d.primeFactors, (p : ℝ)) ^ 2 := Finset.prod_pow d.primeFactors 2 (fun p : ℕ => (p : ℝ))
    _ ≤ (d : ℝ) ^ 2 := pow_le_pow_left₀ (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)) hradR 2

/-- Multiplicativity of `sf4V a` on coprime pairs. -/
lemma sf4V_mul_coprime (a : ℕ) {m n : ℕ} (hcop : Nat.Coprime m n) :
    sf4V a (m * n) = sf4V a m * sf4V a n := by
  by_cases hm : m = 0
  · subst hm; simp [sf4V]
  by_cases hn : n = 0
  · subst hn; simp [sf4V]
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  have hmnpos : 0 < m * n := Nat.mul_pos hmpos hnpos
  unfold sf4V
  have hiff : (0 < m * n ∧ Squarefree (m * n) ∧ Nat.Coprime (m * n) a) ↔
      ((0 < m ∧ Squarefree m ∧ Nat.Coprime m a) ∧ (0 < n ∧ Squarefree n ∧ Nat.Coprime n a)) := by
    rw [Nat.squarefree_mul hcop, Nat.coprime_mul_iff_left]
    tauto
  by_cases h1 : 0 < m ∧ Squarefree m ∧ Nat.Coprime m a
  · by_cases h2 : 0 < n ∧ Squarefree n ∧ Nat.Coprime n a
    · rw [ite_eq_left (hiff.mpr ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2,
        Nat.totient_mul hcop]
      push_cast; ring
    · rw [ite_eq_right (fun h => h2 (hiff.mp h).2), ite_eq_left h1, ite_eq_right h2, mul_zero]
  · rw [ite_eq_right (fun h => h1 (hiff.mp h).1), ite_eq_right h1, zero_mul]

/-- Convolution `∑_{d ∣ q} sf4C a d * (sf4Mu (q / d))^2` on prime powers. -/
private lemma sf4_conv_prime_pow (a p k : ℕ) (hp : p.Prime) :
    sf4V a (p ^ k) = ∑ d ∈ (p ^ k).divisors, sf4C a d * (sf4Mu ((p ^ k) / d)) ^ 2 := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  cases k with
  | zero =>
      simp [sf4V_one, sf4C_one, sf4Mu]
  | succ m =>
      cases m with
      | zero =>
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
            Nat.div_one, Nat.div_self hp.pos]
          have hc1 := sf4C_prime_pow a p 1 hp le_rfl
          rw [pow_one] at hc1
          rw [sf4C_one, hc1, sf4Mu_sq_eq_ite, sf4Mu_sq_eq_ite,
            ite_eq_left ⟨hp.pos, hp.squarefree⟩, ite_eq_left ⟨Nat.one_pos, squarefree_one⟩]
          unfold sf4V sf4Factor
          have hcop : Nat.Coprime p a ↔ ¬ p ∣ a := hp.coprime_iff_not_dvd
          by_cases hdiv : p ∣ a
          · rw [ite_eq_right (fun h => (hcop.mp h.2.2) hdiv), ite_eq_left hdiv]
            norm_num
          · rw [ite_eq_left ⟨hp.pos, hp.squarefree, hcop.mpr hdiv⟩, ite_eq_right hdiv,
              Nat.totient_prime hp]
            have hp1 : 1 ≤ p := hp.one_le
            rw [Nat.cast_sub hp1, Nat.cast_one]
            ring
      | succ r =>
          have hnsf : ¬ Squarefree (p ^ (r + 2)) := by
            intro hsf
            have hdvd : p * p ∣ p ^ (r + 2) := by
              rw [show r + 2 = 2 + r by omega, pow_add, sq]; exact dvd_mul_right _ _
            exact hp.not_isUnit (hsf p hdvd)
          have hV0 : sf4V a (p ^ (r + 2)) = 0 := by
            unfold sf4V; exact ite_eq_right (fun h => hnsf h.2.1)
          rw [hV0]
          have hrange : (∑ j ∈ Finset.range (r + 3), sf4C a (p ^ j) * sf4Mu (p ^ (r + 2) / p ^ j) ^ 2) =
              (∑ j ∈ Finset.range (r + 1), sf4C a (p ^ j) * sf4Mu (p ^ (r + 2) / p ^ j) ^ 2) +
              sf4C a (p ^ (r + 1)) * sf4Mu (p ^ (r + 2) / p ^ (r + 1)) ^ 2 +
              sf4C a (p ^ (r + 2)) * sf4Mu (p ^ (r + 2) / p ^ (r + 2)) ^ 2 := by
            rw [Finset.sum_range_succ, Finset.sum_range_succ]
          rw [hrange]
          have hzero : (∑ j ∈ Finset.range (r + 1), sf4C a (p ^ j) * sf4Mu (p ^ (r + 2) / p ^ j) ^ 2) = 0 := by
            refine Finset.sum_eq_zero (fun j hj => ?_)
            have hjlt : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have hdiv : p ^ (r + 2) / p ^ j = p ^ (r + 2 - j) := Nat.pow_div (by omega) hp.pos
            rw [hdiv, sf4Mu_sq_eq_ite]
            have hnsf' : ¬ Squarefree (p ^ (r + 2 - j)) := by
              intro hsf
              have hdvd : p * p ∣ p ^ (r + 2 - j) := by
                rw [show r + 2 - j = 2 + (r - j) by omega, pow_add, sq]; exact dvd_mul_right _ _
              exact hp.not_isUnit (hsf p hdvd)
            rw [ite_eq_right (fun h => hnsf' h.2), mul_zero]
          rw [hzero, zero_add]
          have hd1 : p ^ (r + 2) / p ^ (r + 1) = p := by
            rw [Nat.pow_div (by omega) hp.pos, show r + 2 - (r + 1) = 1 by omega, pow_one]
          have hd2 : p ^ (r + 2) / p ^ (r + 2) = 1 := Nat.div_self (pow_pos hp.pos _)
          rw [hd1, hd2, sf4Mu_sq_eq_ite, sf4Mu_sq_eq_ite,
            ite_eq_left ⟨hp.pos, hp.squarefree⟩, ite_eq_left ⟨Nat.one_pos, squarefree_one⟩,
            sf4C_prime_pow a p (r + 1) hp (by omega), sf4C_prime_pow a p (r + 2) hp (by omega)]
          have h1 : r + 1 - 1 = r := by omega
          have h2 : r + 2 - 1 = r + 1 := by omega
          rw [h1, h2, pow_succ]
          ring

/-- Multiplicativity of Dirichlet convolution `∑_{d ∣ n} sf4C a d * (sf4Mu (n / d))^2`. -/
private lemma sf4_conv_mul_coprime (a : ℕ) {m n : ℕ} (hcop : Nat.Coprime m n) :
    (∑ d ∈ (m * n).divisors, sf4C a d * sf4Mu ((m * n) / d) ^ 2) =
    (∑ d ∈ m.divisors, sf4C a d * sf4Mu (m / d) ^ 2) *
    (∑ d ∈ n.divisors, sf4C a d * sf4Mu (n / d) ^ 2) := by
  by_cases hm : m = 0
  · subst hm; simp
  by_cases hn : n = 0
  · subst hn; simp
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun (p : ℕ × ℕ) _ => p.1 * p.2) ?_ ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors h1) (Nat.dvd_of_mem_divisors h2),
      mul_ne_zero hm hn⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_product.mp hp₁ with ⟨h11, h12⟩
    rcases Finset.mem_product.mp hp₂ with ⟨h21, h22⟩
    have hd11 : p₁.1 ∣ m := Nat.dvd_of_mem_divisors h11
    have hd12 : p₁.2 ∣ n := Nat.dvd_of_mem_divisors h12
    have hd21 : p₂.1 ∣ m := Nat.dvd_of_mem_divisors h21
    have hd22 : p₂.2 ∣ n := Nat.dvd_of_mem_divisors h22
    have hc12 : Nat.Coprime p₁.1 p₂.2 := hcop.coprime_dvd_left hd11 |>.coprime_dvd_right hd22
    have hc21 : Nat.Coprime p₂.1 p₁.2 := hcop.coprime_dvd_left hd21 |>.coprime_dvd_right hd12
    have h1 : p₁.1 ∣ p₂.1 := hc12.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right p₁.1 p₁.2)
    have h2 : p₂.1 ∣ p₁.1 := hc21.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right p₂.1 p₂.2)
    have heq1 : p₁.1 = p₂.1 := Nat.dvd_antisymm h1 h2
    have hp1pos : 0 < p₁.1 := Nat.pos_of_dvd_of_pos hd11 (Nat.pos_of_ne_zero hm)
    have heq2 : p₁.2 = p₂.2 := Nat.eq_of_mul_eq_mul_left hp1pos (heq1 ▸ heq)
    exact Prod.ext heq1 heq2
  · intro d hd
    have hdiv : d ∣ m * n := Nat.dvd_of_mem_divisors hd
    refine ⟨(Nat.gcd d m, Nat.gcd d n), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d m, hm⟩,
        Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d n, hn⟩⟩
    · have hcop_g : Nat.Coprime (Nat.gcd d m) (Nat.gcd d n) :=
        (hcop.coprime_dvd_left (Nat.gcd_dvd_right d m)).coprime_dvd_right (Nat.gcd_dvd_right d n)
      have h1 : Nat.gcd d m * Nat.gcd d n ∣ d :=
        hcop_g.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d m) (Nat.gcd_dvd_left d n)
      have h2 : d ∣ Nat.gcd d m * Nat.gcd d n := by
        have hd0 : 0 < Nat.gcd d m := Nat.gcd_pos_of_pos_right d (Nat.pos_of_ne_zero hm)
        have hcop_q : Nat.Coprime (d / Nat.gcd d m) (m / Nat.gcd d m) := Nat.coprime_div_gcd_div_gcd hd0
        have hmul_dvd : d / Nat.gcd d m ∣ (m / Nat.gcd d m) * n := by
          have heq1 : Nat.gcd d m * (d / Nat.gcd d m) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d m)
          have heq2 : Nat.gcd d m * ((m / Nat.gcd d m) * n) = m * n := by
            rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right d m)]
          exact (Nat.mul_dvd_mul_iff_left hd0).mp (by rw [heq1, heq2]; exact hdiv)
        have hdn : d / Nat.gcd d m ∣ n := hcop_q.dvd_of_dvd_mul_left hmul_dvd
        have hdd : d / Nat.gcd d m ∣ d := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d m)
        have hdg : d / Nat.gcd d m ∣ Nat.gcd d n := Nat.dvd_gcd hdd hdn
        calc d = Nat.gcd d m * (d / Nat.gcd d m) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d m)).symm
          _ ∣ Nat.gcd d m * Nat.gcd d n := Nat.mul_dvd_mul_left _ hdg
      exact Nat.dvd_antisymm h1 h2
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    have hd1 : p.1 ∣ m := Nat.dvd_of_mem_divisors h1
    have hd2 : p.2 ∣ n := Nat.dvd_of_mem_divisors h2
    have hcp : Nat.Coprime p.1 p.2 := (hcop.coprime_dvd_left hd1).coprime_dvd_right hd2
    have hcq : Nat.Coprime (m / p.1) (n / p.2) :=
      (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hd1)).coprime_dvd_right (Nat.div_dvd_of_dvd hd2)
    have hdiv_eq : (m * n) / (p.1 * p.2) = (m / p.1) * (n / p.2) := by
      rcases hd1 with ⟨a1, rfl⟩
      rcases hd2 with ⟨a2, rfl⟩
      have hp10 : p.1 ≠ 0 := left_ne_zero_of_mul hm
      have hp20 : p.2 ≠ 0 := left_ne_zero_of_mul hn
      rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hp10),
        Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hp20),
        show p.1 * a1 * (p.2 * a2) = (p.1 * p.2) * (a1 * a2) by ring,
        Nat.mul_div_cancel_left _ (Nat.mul_pos (Nat.pos_of_ne_zero hp10) (Nat.pos_of_ne_zero hp20))]
    rw [sf4C_mul_coprime a hcp, hdiv_eq]
    have hmu : sf4Mu ((m / p.1) * (n / p.2)) = sf4Mu (m / p.1) * sf4Mu (n / p.2) := by
      unfold sf4Mu
      rw [ArithmeticFunction.IsMultiplicative.map_mul_of_coprime
        ArithmeticFunction.isMultiplicative_moebius hcq]
      push_cast; rfl
    rw [hmu]; ring

/-- Exact convolution identity `v(a, q) = ∑_{d ∣ q} c(a, d) * μ(q / d)^2` for all `q ≥ 1`. -/
lemma sf4V_eq_conv (a : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    sf4V a q = ∑ d ∈ q.divisors, sf4C a d * (sf4Mu (q / d)) ^ 2 := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp [sf4V_one, sf4C_one, sf4Mu]
  | prime_pow p k hp hk => exact sf4_conv_prime_pow a p k hp
  | coprime m n hm1 hn1 hcop ihm ihn =>
      rw [sf4V_mul_coprime a hcop, sf4_conv_mul_coprime a hcop, ihm (by omega), ihn (by omega)]

/-- Finite-product domination of multiplicative sums `∑_{n=1}^N f n`. -/
private lemma sf4_mult_trunc_le_prod (f : ℕ → ℝ) (hf0 : ∀ n, 0 ≤ f n) (hf1 : f 1 = 1)
    (hfmul : ∀ m n, Nat.Coprime m n → f (m * n) = f m * f n) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, f n) ≤
      ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
        (∑ k ∈ Finset.range (N + 1), f (p ^ k)) := by
  let P := (Finset.Icc 1 N).filter Nat.Prime
  let S := (Finset.Icc 1 N).filter (fun n => ∀ p ∈ n.primeFactors, p ∈ P)
  have hS_eq : S = Finset.Icc 1 N := by
    ext n; simp only [S, P, Finset.mem_filter, Finset.mem_Icc, and_iff_left_iff_imp]
    intro hn p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    exact ⟨⟨hpr.one_le, (Nat.le_of_dvd (by omega) hdvd).trans hn.2⟩, hpr⟩
  have hgeneral : ∀ (Q : Finset ℕ), (∀ p ∈ Q, p.Prime) →
      (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ∀ p ∈ n.primeFactors, p ∈ Q), f n) ≤
        ∏ p ∈ Q, ∑ k ∈ Finset.range (N + 1), f (p ^ k) := by
    intro Q
    induction Q using Finset.induction_on with
    | empty =>
        intro _
        rw [Finset.prod_empty]
        have hsub : (Finset.Icc 1 N).filter (fun n => ∀ p ∈ n.primeFactors, p ∈ (∅ : Finset ℕ)) ⊆ {1} := by
          intro n hn
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
          have hemp : n.primeFactors = ∅ := by
            ext p; simp only [Finset.notMem_empty, iff_false]
            intro hp
            exact Finset.notMem_empty p ((Finset.mem_filter.mp hn).2 p hp)
          have heq1 : n = 1 := by
            by_contra hne
            obtain ⟨p, hpr, hdvd⟩ := Nat.exists_prime_and_dvd hne
            have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hpr, hdvd, by omega⟩
            rw [hemp] at hmem; exact Finset.notMem_empty p hmem
          simp [heq1]
        calc (∑ n ∈ (Finset.Icc 1 N).filter _, f n)
            ≤ ∑ n ∈ ({1} : Finset ℕ), f n := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hf0 _)
          _ = 1 := by simp [hf1]
    | @insert q Q hqnot ih =>
        intro hQpr
        have hqpr : q.Prime := hQpr q (Finset.mem_insert_self q Q)
        have hQpr' : ∀ p ∈ Q, p.Prime := fun p hp => hQpr p (Finset.mem_insert_of_mem hp)
        rw [Finset.prod_insert hqnot]
        let A := (Finset.Icc 1 N).filter (fun n => ∀ p ∈ n.primeFactors, p ∈ insert q Q)
        let B := (Finset.Icc 1 N).filter (fun n => ∀ p ∈ n.primeFactors, p ∈ Q)
        let φ : ℕ → ℕ × ℕ := fun n => (n.factorization q, n / q ^ (n.factorization q))
        have hmul_id : ∀ n ∈ A, q ^ (φ n).1 * (φ n).2 = n := by
          intro n _
          exact Nat.mul_div_cancel' (Nat.ordProj_dvd n q)
        have hcop_id : ∀ n ∈ A, Nat.Coprime (q ^ (φ n).1) (φ n).2 := by
          intro n hn
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
          have hnd : ¬ q ∣ (φ n).2 := Nat.not_dvd_ordCompl hqpr (by omega)
          exact (hqpr.coprime_iff_not_dvd.mpr hnd).pow_left _
        have hmem_img : ∀ n ∈ A, φ n ∈ Finset.range (N + 1) ×ˢ B := by
          intro n hn
          rcases Finset.mem_filter.mp hn with ⟨hnIcc, hnpf⟩
          rcases Finset.mem_Icc.mp hnIcc with ⟨hn1, hnN⟩
          have hdvd : q ^ (φ n).1 ∣ n := Nat.ordProj_dvd n q
          have hpow_le : q ^ (φ n).1 ≤ n := Nat.le_of_dvd (by omega) hdvd
          have hk_lt : (φ n).1 < N + 1 := by
            have h2k : (φ n).1 < 2 ^ (φ n).1 := Nat.lt_two_pow_self
            have h2q : 2 ^ (φ n).1 ≤ q ^ (φ n).1 := Nat.pow_le_pow_left hqpr.two_le _
            omega
          have hmpos : 1 ≤ (φ n).2 := by
            have hm0 : (φ n).2 ≠ 0 := by
              intro h0; have := hmul_id n hn; rw [h0, mul_zero] at this; omega
            omega
          have hmN : (φ n).2 ≤ N := (Nat.div_le_self n _).trans hnN
          have hm_pf : ∀ p ∈ (φ n).2.primeFactors, p ∈ Q := by
            intro p hp
            have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
            have hp_dvd_m : p ∣ (φ n).2 := Nat.dvd_of_mem_primeFactors hp
            have hp_dvd_n : p ∣ n := hp_dvd_m.trans (Nat.div_dvd_of_dvd hdvd)
            have hp_mem : p ∈ insert q Q := hnpf p (Nat.mem_primeFactors.mpr ⟨hpr, hp_dvd_n, by omega⟩)
            rcases Finset.mem_insert.mp hp_mem with rfl | hmemQ
            · exact absurd hp_dvd_m (Nat.not_dvd_ordCompl hqpr (by omega))
            · exact hmemQ
          exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hk_lt,
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmpos, hmN⟩, hm_pf⟩⟩
        have hinj : Set.InjOn φ A := by
          intro n₁ hn₁ n₂ hn₂ heq
          have h1 := hmul_id n₁ hn₁
          have h2 := hmul_id n₂ hn₂
          rw [heq] at h1
          exact h1.symm.trans h2
        have hstep : (∑ n ∈ A, f n) ≤ (∑ k ∈ Finset.range (N + 1), f (q ^ k)) * ∑ m ∈ B, f m := by
          rw [Finset.sum_mul_sum, ← Finset.sum_product']
          have hsum_eq : (∑ n ∈ A, f n) = ∑ p ∈ A.image φ, f (q ^ p.1) * f p.2 := by
            rw [Finset.sum_image hinj]
            refine Finset.sum_congr rfl (fun n hn => ?_)
            rw [← hfmul _ _ (hcop_id n hn), hmul_id n hn]
          rw [hsum_eq]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => mul_nonneg (hf0 _) (hf0 _))
          intro p hp
          rcases Finset.mem_image.mp hp with ⟨n, hnA, rfl⟩
          exact hmem_img n hnA
        exact hstep.trans (mul_le_mul_of_nonneg_left (ih hQpr')
          (Finset.sum_nonneg (fun _ _ => hf0 _)))
  have hres := hgeneral P (fun p hp => (Finset.mem_filter.mp hp).2)
  change (∑ n ∈ S, f n) ≤ _ at hres
  rwa [hS_eq] at hres

/-- Summability of `|sf4C a d| / d ^ (1/8)` for every `a ≥ 1`. -/
lemma sf4C_div_rpow_one_eighth_summable {a : ℕ} (ha : 1 ≤ a) :
    Summable (fun d : ℕ => |sf4C a d| / (d : ℝ) ^ (1 / 8 : ℝ)) := by
  let f : ℕ → ℝ := fun d => if d = 0 then 0 else |sf4C a d| / (d : ℝ) ^ (1 / 8 : ℝ)
  have hf_eq : (fun d : ℕ => |sf4C a d| / (d : ℝ) ^ (1 / 8 : ℝ)) = f := by
    ext d; unfold f
    by_cases hd : d = 0
    · subst hd; simp [sf4C]
    · simp [hd]
  rw [hf_eq]
  have hf0 : ∀ n, 0 ≤ f n := fun n => by unfold f; split_ifs <;> positivity
  have hf1 : f 1 = 1 := by unfold f; simp [sf4C_one]
  have hfmul : ∀ m n, Nat.Coprime m n → f (m * n) = f m * f n := by
    intro m n hcop
    by_cases hm : m = 0
    · subst hm; simp [f]
    by_cases hn : n = 0
    · subst hn; simp [f]
    have hmn : m * n ≠ 0 := mul_ne_zero hm hn
    unfold f
    rw [ite_eq_right hmn, ite_eq_right hm, ite_eq_right hn,
      sf4C_mul_coprime a hcop, abs_mul, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n), mul_div_mul_comm]
  -- Bound the local Euler factor `∑ k ∈ range (N+1), f (p^k)` for every prime `p`.
  have hgeom : ∀ (p N : ℕ), p.Prime →
      (∑ k ∈ Finset.range (N + 1), f (p ^ k)) ≤
        1 + |sf4Factor a p| / ((p : ℝ) ^ (1 / 8 : ℝ) - 1) := by
    intro p N hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
    have hr_pos : 0 < (p : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hp0 _
    have hr_gt1 : 1 < (p : ℝ) ^ (1 / 8 : ℝ) :=
      Real.one_lt_rpow (by linarith) (by norm_num)
    let r : ℝ := ((p : ℝ) ^ (1 / 8 : ℝ))⁻¹
    have hr0 : 0 < r := inv_pos.mpr hr_pos
    have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hr_gt1
    have hsplit : (∑ k ∈ Finset.range (N + 1), f (p ^ k)) =
        1 + ∑ j ∈ Finset.range N, |sf4Factor a p| * r ^ (j + 1) := by
      rw [Finset.sum_range_succ', pow_zero, hf1, add_comm]
      congr 1
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hne : p ^ (j + 1) ≠ 0 := pow_ne_zero _ hp.ne_zero
      unfold f
      rw [ite_eq_right hne, sf4C_prime_pow a p (j + 1) hp (by omega), abs_mul, abs_pow,
        abs_neg, abs_one, one_pow, one_mul, Nat.cast_pow,
        ← Real.rpow_natCast (p : ℝ) (j + 1), ← Real.rpow_mul hp0.le,
        mul_comm ((j + 1 : ℕ) : ℝ) (1 / 8 : ℝ), Real.rpow_mul hp0.le,
        Real.rpow_natCast, div_eq_mul_inv, inv_pow]
    rw [hsplit]
    have hgeom_sum : (∑ j ∈ Finset.range N, r ^ (j + 1)) ≤ r / (1 - r) := by
      have h1 : (∑ j ∈ Finset.range N, r ^ (j + 1)) = r * ∑ j ∈ Finset.range N, r ^ j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
      rw [h1, geom_sum_eq hr1.ne]
      have hnum : (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) := by
        rw [← neg_div_neg_eq]; ring
      rw [hnum, mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      have : 0 ≤ r ^ N := pow_nonneg hr0.le N
      nlinarith
    have hr_eq : r / (1 - r) = 1 / ((p : ℝ) ^ (1 / 8 : ℝ) - 1) := by
      unfold r
      field_simp [hr_pos.ne', (show (p : ℝ) ^ (1 / 8 : ℝ) - 1 ≠ 0 by linarith)]
    calc 1 + ∑ j ∈ Finset.range N, |sf4Factor a p| * r ^ (j + 1)
        = 1 + |sf4Factor a p| * ∑ j ∈ Finset.range N, r ^ (j + 1) := by rw [← Finset.mul_sum]
      _ ≤ 1 + |sf4Factor a p| * (r / (1 - r)) :=
          by exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hgeom_sum (abs_nonneg _))
      _ = 1 + |sf4Factor a p| / ((p : ℝ) ^ (1 / 8 : ℝ) - 1) := by rw [hr_eq, mul_one_div]
  -- Split primes into bad finite set `Bad := (a.primeFactors) ∪ (Finset.Icc 1 256)` and good primes `p > 256, ¬ p ∣ a`.
  let Bad : Finset ℕ := a.primeFactors ∪ Finset.Icc 1 256
  have hsum98 : Summable (fun n : ℕ => (8 : ℝ) / (n : ℝ) ^ (9 / 8 : ℝ)) := by
    have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ (9 / 8 : ℝ))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by norm_num)
    simpa only [div_eq_mul_inv] using h1.mul_left (8 : ℝ)
  let Kbad : ℝ := ∏ p ∈ Bad.filter Nat.Prime, (1 + |sf4Factor a p| / ((p : ℝ) ^ (1 / 8 : ℝ) - 1))
  have hKbad_pos : 0 < Kbad := by
    refine Finset.prod_pos (fun p hp => ?_)
    have hpr : p.Prime := (Finset.mem_filter.mp hp).2
    have hgt1 : 1 < (p : ℝ) ^ (1 / 8 : ℝ) :=
      Real.one_lt_rpow (by exact_mod_cast hpr.one_lt) (by norm_num)
    have hnn : 0 ≤ |sf4Factor a p| / ((p : ℝ) ^ (1 / 8 : ℝ) - 1) := div_nonneg (abs_nonneg _) (by linarith)
    linarith
  have hbound : ∀ N : ℕ, (∑ n ∈ Finset.range N, f n) ≤
      Kbad * Real.exp (∑' n : ℕ, (8 : ℝ) / (n : ℝ) ^ (9 / 8 : ℝ)) := by
    intro N
    have hrange_le : (∑ n ∈ Finset.range N, f n) ≤ ∑ n ∈ Finset.Icc 1 N, f n := by
      have hsub : (Finset.range N).filter (fun n => 1 ≤ n) ⊆ Finset.Icc 1 N := by
        intro n hn; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hn ⊢; omega
      have h0eq : (∑ n ∈ Finset.range N, f n) = ∑ n ∈ (Finset.range N).filter (fun n => 1 ≤ n), f n := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun n => 1 ≤ n)]
        have hzero : (∑ n ∈ (Finset.range N).filter (fun n => ¬ 1 ≤ n), f n) = 0 :=
          Finset.sum_eq_zero (fun n hn => by
            have : n = 0 := by have := (Finset.mem_filter.mp hn).2; omega
            subst this; simp [f])
        linarith
      rw [h0eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hf0 _)
    let P := (Finset.Icc 1 N).filter Nat.Prime
    let Pbad := P.filter (fun p => p ∈ Bad)
    let Pgood := P.filter (fun p => p ∉ Bad)
    have hPsplit : (∏ p ∈ P, ∑ k ∈ Finset.range (N + 1), f (p ^ k)) =
        (∏ p ∈ Pbad, ∑ k ∈ Finset.range (N + 1), f (p ^ k)) *
        (∏ p ∈ Pgood, ∑ k ∈ Finset.range (N + 1), f (p ^ k)) :=
      (Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ Bad) _).symm
    have hbad_le : (∏ p ∈ Pbad, ∑ k ∈ Finset.range (N + 1), f (p ^ k)) ≤ Kbad := by
      have h1 : (∏ p ∈ Pbad, ∑ k ∈ Finset.range (N + 1), f (p ^ k)) ≤
          ∏ p ∈ Pbad, (1 + |sf4Factor a p| / ((p : ℝ) ^ (1 / 8 : ℝ) - 1)) :=
        sf4_prod_le_prod (fun _ _ => Finset.sum_nonneg (fun _ _ => hf0 _))
          (fun p hp => hgeom p N (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2)
      have hsub : Pbad ⊆ Bad.filter Nat.Prime := by
        intro p hp
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).2,
          (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2⟩
      have hge1 : ∀ p ∈ Bad.filter Nat.Prime,
          (1 : ℝ) ≤ 1 + |sf4Factor a p| / ((p : ℝ) ^ (1 / 8 : ℝ) - 1) := by
        intro p hp
        have hpr : p.Prime := (Finset.mem_filter.mp hp).2
        have hgt1 : 1 < (p : ℝ) ^ (1 / 8 : ℝ) :=
          Real.one_lt_rpow (by exact_mod_cast hpr.one_lt) (by norm_num)
        have : 0 ≤ |sf4Factor a p| / ((p : ℝ) ^ (1 / 8 : ℝ) - 1) := div_nonneg (abs_nonneg _) (by linarith)
        linarith
      have hsub_le : (∏ p ∈ Pbad, (1 + |sf4Factor a p| / ((p : ℝ) ^ (1 / 8 : ℝ) - 1))) ≤ Kbad := by
        unfold Kbad
        rw [← Finset.prod_sdiff hsub]
        have h1s : (1 : ℝ) ≤ ∏ p ∈ Bad.filter Nat.Prime \ Pbad,
            (1 + |sf4Factor a p| / ((p : ℝ) ^ (1 / 8 : ℝ) - 1)) :=
          sf4_one_le_prod (fun p hp => hge1 p (Finset.mem_sdiff.mp hp).1)
        have hnn : 0 ≤ ∏ p ∈ Pbad, (1 + |sf4Factor a p| / ((p : ℝ) ^ (1 / 8 : ℝ) - 1)) :=
          Finset.prod_nonneg (fun p hp => by linarith [hge1 p (hsub hp)])
        exact le_mul_of_one_le_left hnn h1s
      exact h1.trans hsub_le
    have hgood_le : (∏ p ∈ Pgood, ∑ k ∈ Finset.range (N + 1), f (p ^ k)) ≤
        Real.exp (∑' n : ℕ, (8 : ℝ) / (n : ℝ) ^ (9 / 8 : ℝ)) := by
      have h1 : (∏ p ∈ Pgood, ∑ k ∈ Finset.range (N + 1), f (p ^ k)) ≤
          ∏ p ∈ Pgood, Real.exp ((8 : ℝ) / (p : ℝ) ^ (9 / 8 : ℝ)) := by
        refine sf4_prod_le_prod (fun _ _ => Finset.sum_nonneg (fun _ _ => hf0 _)) (fun p hp => ?_)
        have hpr : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have hnotbad : p ∉ Bad := (Finset.mem_filter.mp hp).2
        have hpgt : 256 < p := by
          by_contra hle
          exact hnotbad (Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨hpr.one_le, by omega⟩))
        have hnd : ¬ p ∣ a := fun hdiv =>
          hnotbad (Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hpr, hdiv, by omega⟩))
        have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
        have hp18_ge2 : (2 : ℝ) ≤ (p : ℝ) ^ (1 / 8 : ℝ) := by
          have h256 : (256 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 256 ≤ p by omega)
          calc (2 : ℝ) = ((2 : ℝ) ^ (8 : ℕ)) ^ (1 / 8 : ℝ) := by
                rw [← Real.rpow_natCast (2 : ℝ) 8, ← Real.rpow_mul (by norm_num)]; norm_num
            _ = (256 : ℝ) ^ (1 / 8 : ℝ) := by norm_num
            _ ≤ (p : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (by norm_num) h256 (by norm_num)
        have hfac : |sf4Factor a p| ≤ 4 / (p : ℝ) := sf4Factor_abs_le_four_div hpr hnd (by omega)
        have hsub_ge : (1 / 2 : ℝ) * (p : ℝ) ^ (1 / 8 : ℝ) ≤ (p : ℝ) ^ (1 / 8 : ℝ) - 1 := by linarith
        have hterm_le : |sf4Factor a p| / ((p : ℝ) ^ (1 / 8 : ℝ) - 1) ≤ 8 / (p : ℝ) ^ (9 / 8 : ℝ) := by
          calc |sf4Factor a p| / ((p : ℝ) ^ (1 / 8 : ℝ) - 1)
              ≤ (4 / (p : ℝ)) / ((1 / 2 : ℝ) * (p : ℝ) ^ (1 / 8 : ℝ)) :=
                div_le_div₀ (by positivity) hfac (by positivity) hsub_ge
            _ = 8 / ((p : ℝ) * (p : ℝ) ^ (1 / 8 : ℝ)) := by ring
            _ = 8 / (p : ℝ) ^ (9 / 8 : ℝ) := by
                congr 1
                rw [show (p : ℝ) * (p : ℝ) ^ (1 / 8 : ℝ) = (p : ℝ) ^ (1 : ℝ) * (p : ℝ) ^ (1 / 8 : ℝ) by rw [Real.rpow_one],
                  ← Real.rpow_add hp0]
                norm_num
        exact (hgeom p N hpr).trans ((add_le_add le_rfl hterm_le).trans
          (by linarith [Real.add_one_le_exp ((8 : ℝ) / (p : ℝ) ^ (9 / 8 : ℝ))]))
      rw [← Real.exp_sum] at h1
      exact h1.trans (Real.exp_le_exp.mpr
        (hsum98.sum_le_tsum Pgood (fun n _ => by positivity)))
    calc (∑ n ∈ Finset.range N, f n)
        ≤ ∑ n ∈ Finset.Icc 1 N, f n := hrange_le
      _ ≤ ∏ p ∈ P, ∑ k ∈ Finset.range (N + 1), f (p ^ k) := sf4_mult_trunc_le_prod f hf0 hf1 hfmul N
      _ = (∏ p ∈ Pbad, _) * (∏ p ∈ Pgood, _) := hPsplit
      _ ≤ Kbad * Real.exp (∑' n : ℕ, (8 : ℝ) / (n : ℝ) ^ (9 / 8 : ℝ)) :=
          mul_le_mul hbad_le hgood_le (Finset.prod_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => hf0 _))) hKbad_pos.le
  exact summable_of_sum_range_le hf0 hbound

/-- Summability of `|sf4C a d / d|` for every `a ≥ 1`. -/
lemma sf4C_div_summable {a : ℕ} (ha : 1 ≤ a) :
    Summable (fun d : ℕ => |sf4C a d / (d : ℝ)|) := by
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun d => ?_)
    (sf4C_div_rpow_one_eighth_summable ha)
  by_cases hd : d = 0
  · subst hd; simp [sf4C]
  · have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
    rw [abs_div, show |(d : ℝ)| = (d : ℝ) from abs_of_nonneg (Nat.cast_nonneg d)]
    refine div_le_div_of_nonneg_left (abs_nonneg _) (Real.rpow_pos_of_pos (by linarith) _) ?_
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num : (1 / 8 : ℝ) ≤ 1)

/-- Summability of `|sf4C a d| / d ^ (1/4)` for every `a ≥ 1`. -/
lemma sf4C_div_rpow_one_fourth_summable {a : ℕ} (ha : 1 ≤ a) :
    Summable (fun d : ℕ => |sf4C a d| / (d : ℝ) ^ (1 / 4 : ℝ)) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun d => ?_)
    (sf4C_div_rpow_one_eighth_summable ha)
  by_cases hd : d = 0
  · subst hd; simp [sf4C]
  · have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
    exact div_le_div_of_nonneg_left (abs_nonneg _) (Real.rpow_pos_of_pos (by linarith) _)
      (Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num : (1 / 8 : ℝ) ≤ 1 / 4))

end
end Conjectures.TriangleLogSaving.SF4V2

