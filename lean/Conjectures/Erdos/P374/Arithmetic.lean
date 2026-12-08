import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

/-!
CLEAN-ROOM PROOF COMPONENT FOR ERDOS PROBLEM 374 (ARITHMETIC, CRT DENSITY, AND RANKIN BOUND).

ATTRIBUTION (CC BY 4.0):
MATHEMATICAL FRAMEWORK ADAPTED FROM FEDIR YUDIN,
SQUARE PRODUCTS OF FACTORIALS AND A CONJECTURE OF ERDOS AND GRAHAM,
ARXIV:2610.01899V1 (SUBMITTED 1 OCT 2026),
LICENSED UNDER CREATIVE COMMONS ATTRIBUTION 4.0 INTERNATIONAL (CC BY 4.0),
HTTPS://CREATIVECOMMONS.ORG/LICENSES/BY/4.0/ .
THE DENSITY OF THE GOOD SQUAREFREE SET R IS PROVED HERE BY AN ELEMENTARY
CONGRUENCE-CLASS INJECTION MOD Q0 WITHOUT EULER PRODUCTS.
-/

namespace Conjectures.Erdos.P374Aux

open Finset Real
open scoped BigOperators

lemma finsupp_sum_apply' {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (g : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, g i) a = ∑ i ∈ s, g i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Finsupp.add_apply, ih]

lemma nat_prod_primes_dvd' {Q : Finset ℕ} {d : ℕ}
    (hQ : ∀ q ∈ Q, q.Prime) (hd : ∀ q ∈ Q, q ∣ d) : Q.prod id ∣ d := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp
  | insert q s hqs ih =>
    rw [Finset.prod_insert hqs, id_eq]
    have hqp := hQ q (Finset.mem_insert_self q s)
    have hcop : Nat.Coprime q (s.prod id) := by
      refine Nat.Coprime.prod_right fun r hr => ?_
      have hrp := hQ r (Finset.mem_insert_of_mem hr)
      exact (Nat.coprime_primes hqp hrp).2 (fun h => hqs (h ▸ hr))
    exact hcop.mul_dvd_of_dvd_of_dvd (hd q (Finset.mem_insert_self q s))
      (ih (fun r hr => hQ r (Finset.mem_insert_of_mem hr))
          (fun r hr => hd r (Finset.mem_insert_of_mem hr)))

lemma prime_dvd_finset_prod' {ι : Type*} {s : Finset ι} {f : ι → ℕ} {q : ℕ}
    (hq : q.Prime) (hd : q ∣ s.prod f) : ∃ i ∈ s, q ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hd
    exact absurd (Nat.le_of_dvd one_pos hd) (by linarith [hq.two_le])
  | insert a t hat ih =>
    rw [Finset.prod_insert hat] at hd
    rcases hq.dvd_mul.mp hd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a t, h1⟩
    · rcases ih h2 with ⟨i, hi, hdi⟩
      exact ⟨i, Finset.mem_insert_of_mem hi, hdi⟩

lemma theta_eq_sum_ite (x : ℝ) :
    Chebyshev.theta x = ∑ k ∈ Finset.Ioc 0 ⌊x⌋₊, if k.Prime then Real.log (k : ℝ) else 0 := by
  rw [Chebyshev.theta, Finset.sum_filter]

section ElementaryReal

/-- One-line logarithmic upper bound `log x <= x ^ δ / δ` for `x > 0, δ > 0`. -/
lemma log_le_rpow_div {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) :
    Real.log x ≤ x ^ δ / δ := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx δ)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hδ]
  linarith

/-- Convexity bound `exp t - 1 <= 2 * t` on `[0, 1]`. -/
lemma exp_sub_one_le_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp t - 1 ≤ 2 * t := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (show (0 : ℝ) ≤ 1 - t by linarith) ht0 (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at hconv
  have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  nlinarith

/-- Telescoping tail bound `sum_{k in (B, M]} 1/k^2 <= 1/B`. -/
lemma sum_inv_sq_Ioc_le {B M : ℕ} (hB : 1 ≤ B) :
    ∑ k ∈ Finset.Ioc B M, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / (B : ℝ) := by
  induction M with
  | zero =>
    have : Finset.Ioc B 0 = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [this, Finset.sum_empty]
    positivity
  | succ m ih =>
    by_cases hBm : B ≤ m
    · rw [show Finset.Ioc B (m + 1) = insert (m + 1) (Finset.Ioc B m) by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp)]
      have htele : ∀ n : ℕ, B ≤ n →
          ∑ k ∈ Finset.Ioc B n, (1 : ℝ) / ((k : ℝ) - 1) -
          ∑ k ∈ Finset.Ioc B n, (1 : ℝ) / (k : ℝ) = 1 / (B : ℝ) - 1 / (n : ℝ) := by
        intro n hn
        induction n with
        | zero => omega
        | succ r ihr =>
          by_cases hBr : B ≤ r
          · have hins : Finset.Ioc B (r + 1) = insert (r + 1) (Finset.Ioc B r) := by
              ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
            rw [hins, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
            have hcast : ((r + 1 : ℕ) : ℝ) - 1 = (r : ℝ) := by push_cast; ring
            rw [hcast]
            linarith [ihr hBr]
          · have hrB : r + 1 = B := by omega
            have hem : Finset.Ioc B (r + 1) = ∅ := Finset.Ioc_eq_empty (by omega)
            rw [hem, Finset.sum_empty, Finset.sum_empty, hrB, sub_self, sub_self]
      have hstep : ∀ k ∈ Finset.Ioc B (m + 1),
          (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := by
        intro k hk
        have hk2 : 2 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
        have hkr : (0 : ℝ) < (k : ℝ) := by positivity
        have hkm : (0 : ℝ) < (k : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
          linarith
        rw [div_sub_div _ _ hkm.ne' hkr.ne', div_le_div_iff₀ (sq_pos_of_pos hkr) (mul_pos hkm hkr)]
        nlinarith
      calc (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 + ∑ k ∈ Finset.Ioc B m, (1 : ℝ) / (k : ℝ) ^ 2
          = ∑ k ∈ Finset.Ioc B (m + 1), (1 : ℝ) / (k : ℝ) ^ 2 := by
              rw [show Finset.Ioc B (m + 1) = insert (m + 1) (Finset.Ioc B m) by
                ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega,
                Finset.sum_insert (by simp)]
        _ ≤ ∑ k ∈ Finset.Ioc B (m + 1), (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) :=
              Finset.sum_le_sum hstep
        _ = 1 / (B : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
              rw [Finset.sum_sub_distrib]; exact htele (m + 1) (by omega)
        _ ≤ 1 / (B : ℝ) := by
              have : (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) := by positivity
              linarith
    · have hem : Finset.Ioc B (m + 1) = ∅ := Finset.Ioc_eq_empty (by omega)
      rw [hem, Finset.sum_empty]
      positivity

/-- Harmonic upper bound `sum_{k=1}^{M-1} 1/(k+1) <= log M` for `M >= 1`. -/
lemma sum_inv_succ_le_log {M : ℕ} (hM : 1 ≤ M) :
    ∑ k ∈ Finset.Icc 1 (M - 1), (1 : ℝ) / ((k : ℝ) + 1) ≤ Real.log (M : ℝ) := by
  induction M with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ r =>
      have hins : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      simp only [Nat.add_sub_cancel] at ih ⊢
      rw [hins, Finset.sum_insert (by simp)]
      have hr1 : (0 : ℝ) < (r + 1 : ℕ) := by positivity
      have hr2 : (0 : ℝ) < (r + 2 : ℕ) := by positivity
      have hlog_step : (1 : ℝ) / (((r + 1 : ℕ) : ℝ) + 1) ≤
          Real.log ((r + 2 : ℕ) : ℝ) - Real.log ((r + 1 : ℕ) : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (div_pos hr1 hr2)
        rw [Real.log_div hr1.ne' hr2.ne'] at h
        have hcast : ((r + 2 : ℕ) : ℝ) = ((r + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        have hdiff : 1 - ((r + 1 : ℕ) : ℝ) / ((r + 2 : ℕ) : ℝ) =
            1 / (((r + 1 : ℕ) : ℝ) + 1) := by
          rw [hcast]; field_simp; ring
        linarith
      linarith [ih (by omega)]

/-- Harmonic lower bound `log (M2 + 1) - log (M1 + 2) <= sum_{k=M1+1}^{M2-1} 1/(k+1)`. -/
lemma log_le_sum_inv_succ {M₁ M₂ : ℕ} (h : M₁ + 1 ≤ M₂) :
    Real.log ((M₂ : ℝ) + 1) - Real.log ((M₁ : ℝ) + 2) ≤
      ∑ k ∈ Finset.Icc (M₁ + 1) (M₂ - 1), (1 : ℝ) / ((k : ℝ) + 1) := by
  induction M₂ with
  | zero => omega
  | succ m ih =>
    by_cases hlt : M₁ + 1 ≤ m
    · have hins : Finset.Icc (M₁ + 1) m = insert m (Finset.Icc (M₁ + 1) (m - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      simp only [Nat.add_sub_cancel]
      rw [hins, Finset.sum_insert (by simp; omega)]
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hstep : Real.log ((m : ℝ) + 2) - Real.log ((m : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hm2 hm1)
        rw [Real.log_div hm2.ne' hm1.ne'] at h1
        have heq : ((m : ℝ) + 2) / ((m : ℝ) + 1) - 1 = 1 / ((m : ℝ) + 1) := by
          field_simp; ring
        linarith
      have hcast : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by push_cast; ring
      rw [hcast]
      linarith [ih hlt]
    · have hm : m = M₁ := by omega
      subst m
      have hem : Finset.Icc (M₁ + 1) (M₁ + 1 - 1) = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hem, Finset.sum_empty]
      have hcast : ((M₁ + 1 : ℕ) : ℝ) + 1 = (M₁ : ℝ) + 2 := by push_cast; ring
      rw [hcast, sub_self]

/-- Discrete Abel summation formula for `sum_{k=M1+1}^{M2} f k / k`. -/
lemma abel_sum_inv (f : ℕ → ℝ) {M₁ M₂ : ℕ} (h : M₁ + 1 ≤ M₂) :
    let S (k : ℕ) : ℝ := ∑ j ∈ Finset.Icc 1 k, f j
    ∑ k ∈ Finset.Icc (M₁ + 1) M₂, f k / (k : ℝ) =
      S M₂ / (M₂ : ℝ) - S M₁ / ((M₁ : ℝ) + 1) +
        ∑ k ∈ Finset.Icc (M₁ + 1) (M₂ - 1), S k / ((k : ℝ) * ((k : ℝ) + 1)) := by
  intro S
  induction M₂ with
  | zero => omega
  | succ m ih =>
    by_cases hlt : M₁ + 1 ≤ m
    · have hins1 : Finset.Icc (M₁ + 1) (m + 1) = insert (m + 1) (Finset.Icc (M₁ + 1) m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hins2 : Finset.Icc (M₁ + 1) m = insert m (Finset.Icc (M₁ + 1) (m - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hSstep : S (m + 1) = S m + f (m + 1) := by
        dsimp only [S]
        rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp)]
        ring
      simp only [Nat.add_sub_cancel]
      rw [hins1, Finset.sum_insert (by simp), ih hlt, hins2, Finset.sum_insert (by simp; omega),
        hSstep]
      have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp [hm_ne, hm1_ne]
      ring
    · have hm : m = M₁ := by omega
      subst m
      have hsingle : Finset.Icc (M₁ + 1) (M₁ + 1) = {M₁ + 1} := Finset.Icc_self (M₁ + 1)
      have hem : Finset.Icc (M₁ + 1) (M₁ + 1 - 1) = ∅ := Finset.Icc_eq_empty (by omega)
      have hSstep : S (M₁ + 1) = S M₁ + f (M₁ + 1) := by
        dsimp only [S]
        rw [show Finset.Icc 1 (M₁ + 1) = insert (M₁ + 1) (Finset.Icc 1 M₁) by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp)]
        ring
      rw [hsingle, Finset.sum_singleton, hem, Finset.sum_empty, add_zero, hSstep]
      have hne : (M₁ : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp [hne]
      ring

/-- Unconditional Mertens upper bound `sum_{p <= y} log p / p <= 5 * log y` for `y >= 2`. -/
lemma mertens_upper_uncond {y : ℝ} (hy : 2 ≤ y) :
    ∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤
      5 * Real.log y := by
  set M : ℕ := ⌊y⌋₊ with hM_def
  have hM2 : 2 ≤ M := Nat.le_floor (by exact_mod_cast hy)
  have hMy : (M : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  let f (k : ℕ) : ℝ := if k.Prime then Real.log (k : ℝ) else 0
  have hsum_eq : ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) =
      ∑ k ∈ Finset.Icc 1 M, f k / (k : ℝ) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    dsimp only [f]
    split_ifs <;> simp
  have hS_eq : ∀ k : ℕ, ∑ j ∈ Finset.Icc 1 k, f j = Chebyshev.theta (k : ℝ) := by
    intro k
    rw [theta_eq_sum_ite, Nat.floor_natCast,
      show Finset.Ioc 0 k = Finset.Icc 1 k from (Finset.Icc_succ_left_eq_Ioc 0 k).symm]
  have hS_le : ∀ k : ℕ, ∑ j ∈ Finset.Icc 1 k, f j ≤ Real.log 4 * (k : ℝ) := by
    intro k
    rw [hS_eq k]
    exact Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg k)
  rw [hsum_eq]
  have habel := abel_sum_inv f (M₁ := 0) (M₂ := M) (by omega)
  simp only [Nat.cast_zero, zero_add, Finset.Icc_eq_empty (by omega : ¬(1 ≤ 0)),
    Finset.sum_empty, zero_div, sub_zero] at habel
  rw [habel]
  have hterm1 : (∑ j ∈ Finset.Icc 1 M, f j) / (M : ℝ) ≤ Real.log 4 := by
    rw [div_le_iff₀ hMpos]
    exact hS_le M
  have hterm2 : ∑ k ∈ Finset.Icc 1 (M - 1),
      (∑ j ∈ Finset.Icc 1 k, f j) / ((k : ℝ) * ((k : ℝ) + 1)) ≤
      Real.log 4 * Real.log (M : ℝ) := by
    calc _ ≤ ∑ k ∈ Finset.Icc 1 (M - 1), Real.log 4 * (1 / ((k : ℝ) + 1)) := by
            apply Finset.sum_le_sum
            intro k hk
            have hkpos : (0 : ℝ) < (k : ℝ) := by
              exact_mod_cast (Finset.mem_Icc.mp hk).1
            have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
            have hsk := hS_le k
            rw [div_le_iff₀ (mul_pos hkpos hk1pos)]
            have heq : Real.log 4 * (1 / ((k : ℝ) + 1)) * ((k : ℝ) * ((k : ℝ) + 1)) =
                Real.log 4 * (k : ℝ) := by field_simp [hk1pos.ne']
            linarith
      _ = Real.log 4 * ∑ k ∈ Finset.Icc 1 (M - 1), (1 : ℝ) / ((k : ℝ) + 1) :=
            (Finset.mul_sum ..).symm
      _ ≤ Real.log 4 * Real.log (M : ℝ) :=
            mul_le_mul_of_nonneg_left (sum_inv_succ_le_log (by omega))
              (Real.log_nonneg (by norm_num))
  have hlog4 : Real.log 4 ≤ 7 / 5 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have hlog2 : (1 : ℝ) ≤ 2 * Real.log y := by
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hy
    linarith [Real.log_two_gt_d9]
  have hlogM : Real.log (M : ℝ) ≤ Real.log y := Real.log_le_log hMpos hMy
  have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
  nlinarith

/-- Unconditional Chebyshev prime-count upper bound `pi(c) <= 4 * c / log c` for `c >= 16`. -/
lemma prime_count_upper_uncond {c : ℕ} (hc : 16 ≤ c) :
    (((Finset.Icc 1 c).filter Nat.Prime).card : ℝ) ≤ 4 * (c : ℝ) / Real.log (c : ℝ) := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (c : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < c))
  let P := (Finset.Icc 1 c).filter Nat.Prime
  let Plo : Finset ℕ := P.filter (fun p : ℕ => (p : ℝ) ≤ Real.sqrt (c : ℝ))
  let Phi : Finset ℕ := P.filter (fun p : ℕ => Real.sqrt (c : ℝ) < (p : ℝ))
  have hcard_split : P.card ≤ Plo.card + Phi.card := by
    have hsub : P ⊆ Plo ∪ Phi := by
      intro p hp
      by_cases h : (p : ℝ) ≤ Real.sqrt (c : ℝ)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, lt_of_not_ge h⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hPlo : (Plo.card : ℝ) ≤ Real.sqrt (c : ℝ) := by
    have hsub : Plo ⊆ Finset.Icc 1 ⌊Real.sqrt (c : ℝ)⌋₊ := by
      intro p hp
      have hm := Finset.mem_filter.mp hp
      have hp1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm.1).1).1
      exact Finset.mem_Icc.mpr ⟨hp1, Nat.le_floor hm.2⟩
    have h1 : (Plo.card : ℝ) ≤ (⌊Real.sqrt (c : ℝ)⌋₊ : ℝ) := by
      have := Finset.card_le_card hsub
      rw [Nat.card_Icc] at this
      exact_mod_cast (by omega : Plo.card ≤ ⌊Real.sqrt (c : ℝ)⌋₊)
    exact h1.trans (Nat.floor_le (Real.sqrt_nonneg _))
  have hPhi : (Phi.card : ℝ) * (Real.log (c : ℝ) / 2) ≤ Chebyshev.theta (c : ℝ) := by
    have htheta_eq : Chebyshev.theta (c : ℝ) = ∑ p ∈ P, Real.log (p : ℝ) := by
      rw [Chebyshev.theta, Nat.floor_natCast,
        show Finset.Ioc 0 c = Finset.Icc 1 c from (Finset.Icc_succ_left_eq_Ioc 0 c).symm]
    rw [htheta_eq]
    calc (Phi.card : ℝ) * (Real.log (c : ℝ) / 2)
        = ∑ _p ∈ Phi, Real.log (c : ℝ) / 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ Phi, Real.log (p : ℝ) := by
          apply Finset.sum_le_sum
          intro p hp
          have hlt := (Finset.mem_filter.mp hp).2
          have hlog_sq : Real.log (Real.sqrt (c : ℝ)) = Real.log (c : ℝ) / 2 := by
            rw [Real.log_sqrt hc_pos.le]
          rw [← hlog_sq]
          exact Real.log_le_log (Real.sqrt_pos.mpr hc_pos) hlt.le
      _ ≤ ∑ p ∈ P, Real.log (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ =>
            Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le)
  have htheta_ub : Chebyshev.theta (c : ℝ) ≤ Real.log 4 * (c : ℝ) :=
    Chebyshev.theta_le_log4_mul_x hc_pos.le
  have hlog4 : Real.log 4 ≤ 7 / 5 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have hPlo_mul : (Plo.card : ℝ) * Real.log (c : ℝ) ≤ 1.2 * (c : ℝ) := by
    have hsq4 : (4 : ℝ) ≤ Real.sqrt (c : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hc_pos.le]
      norm_num
      exact_mod_cast (by omega : 16 ≤ c)
    have h2 : (2 : ℝ) ≤ Real.sqrt (Real.sqrt (c : ℝ)) := by
      rw [Real.le_sqrt (by norm_num) (Real.sqrt_nonneg _)]
      norm_num; exact hsq4
    have h3 : Real.log (c : ℝ) ≤ 4 * (Real.sqrt (Real.sqrt (c : ℝ)) - 1) := by
      have hs := Real.log_le_sub_one_of_pos
        (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hc_pos))
      rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hc_pos.le] at hs
      linarith
    set t := Real.sqrt (Real.sqrt (c : ℝ))
    have ht2 : t * t = Real.sqrt (c : ℝ) := Real.mul_self_sqrt (Real.sqrt_nonneg _)
    have hlog_le_sq : Real.log (c : ℝ) ≤ 1.2 * Real.sqrt (c : ℝ) := by
      rw [← ht2]
      have : 4 * (t - 1) ≤ 1.2 * (t * t) := by
        nlinarith [sq_nonneg (t - 2), h2]
      linarith
    have hss : Real.sqrt (c : ℝ) * Real.sqrt (c : ℝ) = (c : ℝ) := Real.mul_self_sqrt hc_pos.le
    calc (Plo.card : ℝ) * Real.log (c : ℝ)
        ≤ Real.sqrt (c : ℝ) * (1.2 * Real.sqrt (c : ℝ)) :=
          mul_le_mul hPlo hlog_le_sq hlog_pos.le (Real.sqrt_nonneg _)
      _ = 1.2 * (c : ℝ) := by rw [← mul_assoc, mul_comm (Real.sqrt _), mul_assoc, hss]
  rw [le_div_iff₀ hlog_pos]
  have hcast_split : (P.card : ℝ) ≤ (Plo.card : ℝ) + (Phi.card : ℝ) := by exact_mod_cast hcard_split
  nlinarith

end ElementaryReal

section SquarefreePart

/-- Squarefree part of `v`: product of primes dividing `v` to an odd exponent. -/
def sqfreePart (v : ℕ) : ℕ :=
  (v.primeFactors.filter (fun p => Odd (v.factorization p))).prod id

lemma sqfreePart_pos (v : ℕ) : 0 < sqfreePart v := by
  dsimp only [sqfreePart]
  exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

lemma sqfreePart_ne_zero (v : ℕ) : sqfreePart v ≠ 0 := (sqfreePart_pos v).ne'

lemma sqfreePart_factorization (v p : ℕ) :
    (sqfreePart v).factorization p =
      if p ∈ v.primeFactors ∧ Odd (v.factorization p) then 1 else 0 := by
  classical
  dsimp only [sqfreePart]
  have hne : ∀ q ∈ v.primeFactors.filter (fun q => Odd (v.factorization q)), id q ≠ 0 :=
    fun q hq => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero
  rw [Nat.factorization_prod hne, finsupp_sum_apply']
  by_cases hp : p ∈ v.primeFactors ∧ Odd (v.factorization p)
  · rw [if_pos hp, Finset.sum_eq_single p]
    · exact (Nat.prime_of_mem_primeFactors hp.1).factorization_self
    · intro q hq hqp
      have hqp' := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      rw [id_eq, hqp'.factorization, Finsupp.single_apply, if_neg hqp]
    · intro hnot; exact absurd (Finset.mem_filter.mpr hp) hnot
  · rw [if_neg hp]
    apply Finset.sum_eq_zero
    intro q hq
    have hqp : q ≠ p := fun h => hp (h ▸ Finset.mem_filter.mp hq)
    have hqprime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    rw [id_eq, hqprime.factorization, Finsupp.single_apply, if_neg hqp]

lemma sqfreePart_squarefree (v : ℕ) : Squarefree (sqfreePart v) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hdvd
  have hpp : p.Prime := hp
  have hle : (p * p).factorization p ≤ (sqfreePart v).factorization p :=
    (Nat.factorization_le_iff_dvd (mul_ne_zero hpp.ne_zero hpp.ne_zero)
      (sqfreePart_ne_zero v)).2 hdvd p
  rw [Nat.factorization_mul hpp.ne_zero hpp.ne_zero, Finsupp.add_apply,
    hpp.factorization_self, sqfreePart_factorization] at hle
  split_ifs at hle <;> omega

lemma exists_mul_sq_eq_self {v : ℕ} (hv : 1 ≤ v) :
    ∃ u : ℕ, 1 ≤ u ∧ v = sqfreePart v * u ^ 2 := by
  let u : ℕ := v.primeFactors.prod (fun p => p ^ (v.factorization p / 2))
  have hu_pos : 0 < u := Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  refine ⟨u, hu_pos, ?_⟩
  apply Nat.eq_of_factorization_eq (by omega) (mul_ne_zero (sqfreePart_ne_zero v) (pow_ne_zero 2 hu_pos.ne'))
  intro p
  rw [Nat.factorization_mul (sqfreePart_ne_zero v) (pow_ne_zero 2 hu_pos.ne'),
    Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    sqfreePart_factorization]
  have huf : u.factorization p = v.factorization p / 2 := by
    dsimp only [u]
    have hne : ∀ q ∈ v.primeFactors, q ^ (v.factorization q / 2) ≠ 0 :=
      fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero
    rw [Nat.factorization_prod hne, finsupp_sum_apply']
    by_cases hp : p ∈ v.primeFactors
    · rw [Finset.sum_eq_single p]
      · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          (Nat.prime_of_mem_primeFactors hp).factorization_self, mul_one]
      · intro q hq hqp
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          (Nat.prime_of_mem_primeFactors hq).factorization, Finsupp.single_apply,
          if_neg hqp, mul_zero]
      · intro hnot; exact absurd hp hnot
    · have hv0 : v.factorization p = 0 := Finsupp.notMem_support_iff.mp (by
        simpa only [Nat.support_factorization] using hp)
      rw [hv0, Nat.zero_div]
      apply Finset.sum_eq_zero
      intro q hq
      have hqp : q ≠ p := fun h => hp (h ▸ hq)
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        (Nat.prime_of_mem_primeFactors hq).factorization, Finsupp.single_apply,
        if_neg hqp, mul_zero]
  rw [huf]
  by_cases hp : p ∈ v.primeFactors
  · by_cases hodd : Odd (v.factorization p)
    · rw [if_pos ⟨hp, hodd⟩]
      rcases hodd with ⟨k, hk⟩
      omega
    · rw [if_neg (fun h => hodd h.2)]
      rw [Nat.not_odd_iff_even] at hodd
      rcases hodd with ⟨k, hk⟩
      omega
  · have hv0 : v.factorization p = 0 := Finsupp.notMem_support_iff.mp (by
      simpa only [Nat.support_factorization] using hp)
    rw [if_neg (fun h => hp h.1), hv0]

lemma sqfreePart_le {v : ℕ} (hv : 1 ≤ v) : sqfreePart v ≤ v := by
  obtain ⟨u, hu, heq⟩ := exists_mul_sq_eq_self hv
  have hu2 : 1 ≤ u ^ 2 := by nlinarith
  calc sqfreePart v = sqfreePart v * 1 := (mul_one _).symm
    _ ≤ sqfreePart v * u ^ 2 := Nat.mul_le_mul_left _ hu2
    _ = v := heq.symm

lemma sqfreePart_dvd (v : ℕ) : sqfreePart v ∣ v := by
  by_cases hv : v = 0
  · rw [hv]; exact dvd_zero _
  · obtain ⟨u, _, heq⟩ := exists_mul_sq_eq_self (Nat.pos_of_ne_zero hv)
    exact ⟨u ^ 2, heq⟩

lemma sqfreePart_eq_self_of_squarefree {a : ℕ} (ha : 1 ≤ a) (hsq : Squarefree a) :
    sqfreePart a = a := by
  apply Nat.eq_of_factorization_eq (sqfreePart_ne_zero a) (by omega)
  intro p
  rw [sqfreePart_factorization]
  by_cases hp : p ∈ a.primeFactors
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hge1 : 1 ≤ a.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa [Nat.support_factorization] using hp))
    have hle1 : a.factorization p ≤ 1 := by
      by_contra h2
      have hdvd : p * p ∣ a := by
        rw [← Nat.factorization_le_iff_dvd (mul_ne_zero hpp.ne_zero hpp.ne_zero) (by omega)]
        intro q
        rw [Nat.factorization_mul hpp.ne_zero hpp.ne_zero, Finsupp.add_apply, hpp.factorization,
          Finsupp.single_apply]
        split_ifs with hq
        · subst hq; omega
        · simp
      exact Nat.squarefree_iff_prime_squarefree.mp hsq p hpp hdvd
    have h1 : a.factorization p = 1 := by omega
    rw [h1, if_pos ⟨hp, odd_one⟩]
  · have ha0 : a.factorization p = 0 := Finsupp.notMem_support_iff.mp (by
      simpa only [Nat.support_factorization] using hp)
    rw [if_neg (fun h => hp h.1), ha0]

lemma isSquare_iff_sqfreePart_eq_one {v : ℕ} (hv : 1 ≤ v) :
    IsSquare v ↔ sqfreePart v = 1 := by
  constructor
  · rintro ⟨w, hw⟩
    apply Nat.eq_of_factorization_eq (sqfreePart_ne_zero v) one_ne_zero
    intro p
    rw [sqfreePart_factorization, Nat.factorization_one, Finsupp.zero_apply]
    have hw_ne : w ≠ 0 := by intro h; rw [h, mul_zero] at hw; omega
    have hev : Even (v.factorization p) := by
      rw [hw, Nat.factorization_mul hw_ne hw_ne, Finsupp.add_apply]
      exact ⟨w.factorization p, rfl⟩
    rw [if_neg (fun h => (Nat.not_odd_iff_even.mpr hev) h.2)]
  · intro h1
    obtain ⟨u, _, heq⟩ := exists_mul_sq_eq_self hv
    rw [h1, one_mul, sq] at heq
    exact ⟨u, heq⟩

lemma sqfreePart_mul_gcd_sq {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    sqfreePart (a * b) * (Nat.gcd (sqfreePart a) (sqfreePart b)) ^ 2 =
      sqfreePart a * sqfreePart b := by
  have hab_ne : a * b ≠ 0 := mul_ne_zero (by omega) (by omega)
  have hg_ne : Nat.gcd (sqfreePart a) (sqfreePart b) ≠ 0 :=
    Nat.gcd_ne_zero_left (sqfreePart_ne_zero a)
  apply Nat.eq_of_factorization_eq
    (mul_ne_zero (sqfreePart_ne_zero _) (pow_ne_zero 2 hg_ne))
    (mul_ne_zero (sqfreePart_ne_zero _) (sqfreePart_ne_zero _))
  intro p
  rw [Nat.factorization_mul (sqfreePart_ne_zero _) (pow_ne_zero 2 hg_ne),
    Nat.factorization_mul (sqfreePart_ne_zero _) (sqfreePart_ne_zero _),
    Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_gcd (sqfreePart_ne_zero a) (sqfreePart_ne_zero b),
    Finsupp.inf_apply, sqfreePart_factorization, sqfreePart_factorization, sqfreePart_factorization]
  have hmem_of_odd : ∀ {x : ℕ}, x ≠ 0 → Odd (x.factorization p) → p ∈ x.primeFactors := by
    intro x _ hodd
    have hne : x.factorization p ≠ 0 := by rcases hodd with ⟨k, hk⟩; omega
    simpa only [Nat.support_factorization] using Finsupp.mem_support_iff.mpr hne
  have hfac_mul : (a * b).factorization p = a.factorization p + b.factorization p := by
    rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply]
  by_cases hoa : Odd (a.factorization p) <;> by_cases hob : Odd (b.factorization p)
  · have hev : ¬ Odd ((a * b).factorization p) := by
      rw [hfac_mul]; rcases hoa with ⟨k, hk⟩; rcases hob with ⟨l, hl⟩
      exact Nat.not_odd_iff_even.mpr ⟨k + l + 1, by omega⟩
    rw [if_neg (fun h => hev h.2), if_pos ⟨hmem_of_odd (by omega) hoa, hoa⟩,
      if_pos ⟨hmem_of_odd (by omega) hob, hob⟩]
    simp
  · have hodd : Odd ((a * b).factorization p) := by
      rw [hfac_mul]; rw [Nat.not_odd_iff_even] at hob
      rcases hoa with ⟨k, hk⟩; rcases hob with ⟨l, hl⟩; exact ⟨k + l, by omega⟩
    rw [if_pos ⟨hmem_of_odd hab_ne hodd, hodd⟩,
      if_pos ⟨hmem_of_odd (by omega) hoa, hoa⟩, if_neg (fun h => hob h.2)]
    simp
  · have hodd : Odd ((a * b).factorization p) := by
      rw [hfac_mul]; rw [Nat.not_odd_iff_even] at hoa
      rcases hoa with ⟨k, hk⟩; rcases hob with ⟨l, hl⟩; exact ⟨k + l, by omega⟩
    rw [if_pos ⟨hmem_of_odd hab_ne hodd, hodd⟩,
      if_neg (fun h => hoa h.2), if_pos ⟨hmem_of_odd (by omega) hob, hob⟩]
    simp
  · have hev : ¬ Odd ((a * b).factorization p) := by
      rw [hfac_mul]; rw [Nat.not_odd_iff_even] at hoa hob
      rcases hoa with ⟨k, hk⟩; rcases hob with ⟨l, hl⟩
      exact Nat.not_odd_iff_even.mpr ⟨k + l, by omega⟩
    rw [if_neg (fun h => hev h.2), if_neg (fun h => hoa h.2), if_neg (fun h => hob h.2)]
    simp

lemma isSquare_cancel_sq {t w : ℕ} (hw : 1 ≤ w) (h : IsSquare (t * w ^ 2)) : IsSquare t := by
  by_cases ht : t = 0
  · subst ht; exact ⟨0, rfl⟩
  have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht
  have hw2 : 1 ≤ w ^ 2 := by nlinarith
  have hsqw : sqfreePart (w ^ 2) = 1 :=
    (isSquare_iff_sqfreePart_eq_one hw2).mp ⟨w, sq w⟩
  have hid := sqfreePart_mul_gcd_sq ht1 hw2
  rw [hsqw, Nat.gcd_one_right, one_pow, mul_one, mul_one] at hid
  rw [isSquare_iff_sqfreePart_eq_one ht1, ← hid]
  exact (isSquare_iff_sqfreePart_eq_one (Nat.mul_pos ht1 hw2)).mp h

lemma isSquare_mul_implies_sqfreePart_eq {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : IsSquare (a * b)) : sqfreePart a = sqfreePart b := by
  have h1 : sqfreePart (a * b) = 1 :=
    (isSquare_iff_sqfreePart_eq_one (Nat.mul_pos ha hb)).mp h
  have hid := sqfreePart_mul_gcd_sq ha hb
  rw [h1, one_mul] at hid
  set g := Nat.gcd (sqfreePart a) (sqfreePart b)
  have hga : g ≤ sqfreePart a := Nat.le_of_dvd (sqfreePart_pos a) (Nat.gcd_dvd_left _ _)
  have hgb : g ≤ sqfreePart b := Nat.le_of_dvd (sqfreePart_pos b) (Nat.gcd_dvd_right _ _)
  have hg1 : 1 ≤ g := Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left (sqfreePart_ne_zero a))
  nlinarith

lemma card_divisors_le_two_pow_primeFactors_of_squarefree {m : ℕ} (hm : 1 ≤ m)
    (hsq : Squarefree m) : m.divisors.card ≤ 2 ^ m.primeFactors.card := by
  rw [← Finset.card_powerset]
  apply Finset.card_le_card_of_injOn Nat.primeFactors
  · intro d hd
    have hdm := (Nat.mem_divisors.mp hd).1
    exact Finset.mem_coe.mpr (Finset.mem_powerset.mpr (Nat.primeFactors_mono hdm (by omega)))
  · intro d₁ hd₁ d₂ hd₂ heq
    have hdvd₁ := (Nat.mem_divisors.mp hd₁).1
    have hdvd₂ := (Nat.mem_divisors.mp hd₂).1
    have hne₁ : d₁ ≠ 0 := fun h => by rw [h, zero_dvd_iff] at hdvd₁; omega
    have hne₂ : d₂ ≠ 0 := fun h => by rw [h, zero_dvd_iff] at hdvd₂; omega
    have hsq₁ : Squarefree d₁ := hsq.squarefree_of_dvd hdvd₁
    have hsq₂ : Squarefree d₂ := hsq.squarefree_of_dvd hdvd₂
    have h1 := sqfreePart_eq_self_of_squarefree (Nat.pos_of_ne_zero hne₁) hsq₁
    have h2 := sqfreePart_eq_self_of_squarefree (Nat.pos_of_ne_zero hne₂) hsq₂
    have hprod_eq : ∀ {d : ℕ}, 1 ≤ d → Squarefree d → sqfreePart d = d.primeFactors.prod id := by
      intro d hd hsd
      dsimp only [sqfreePart]
      congr 1
      apply Finset.filter_true_of_mem
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hge1 : 1 ≤ d.factorization p :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa [Nat.support_factorization] using hp))
      have hle1 : d.factorization p ≤ 1 := by
        by_contra hgt
        have hppd : p * p ∣ d := by
          rw [← Nat.factorization_le_iff_dvd (mul_ne_zero hpp.ne_zero hpp.ne_zero) (by omega)]
          intro q
          rw [Nat.factorization_mul hpp.ne_zero hpp.ne_zero, Finsupp.add_apply,
            hpp.factorization, Finsupp.single_apply]
          split_ifs with hq
          · subst hq; omega
          · simp
        exact Nat.squarefree_iff_prime_squarefree.mp hsd p hpp hppd
      rw [show d.factorization p = 1 by omega]
      exact odd_one
    rw [← h1, ← h2, hprod_eq (Nat.pos_of_ne_zero hne₁) hsq₁,
      hprod_eq (Nat.pos_of_ne_zero hne₂) hsq₂, heq]

end SquarefreePart

section FactorialAndDesc

lemma not_dvd_factorial_of_lt {c p : ℕ} (hp : p.Prime) (hlt : c < p) : ¬ p ∣ c.factorial :=
  fun h => absurd (hp.dvd_factorial.mp h) (by omega)

lemma factorization_factorial_eq_one_of_half_lt {c p : ℕ} (hp : p.Prime)
    (hlo : c / 2 < p) (hhi : p ≤ c) : c.factorial.factorization p = 1 := by
  induction c with
  | zero => omega
  | succ k ih =>
    rw [Nat.factorial_succ,
      Nat.factorization_mul (by omega) (Nat.factorial_ne_zero k), Finsupp.add_apply]
    by_cases hkp : k + 1 = p
    · rw [hkp, hp.factorization_self]
      have hndvd : ¬ p ∣ k.factorial := not_dvd_factorial_of_lt hp (by omega)
      rw [Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]
    · have hlt : p ≤ k := by omega
      have hlo' : k / 2 < p := by omega
      have h2p : k + 1 < 2 * p := by omega
      have hndvd : ¬ p ∣ (k + 1) := by
        rintro ⟨t, ht⟩
        rcases t with _ | _ | t'
        · simp at ht
        · omega
        · nlinarith
      rw [Nat.factorization_eq_zero_of_not_dvd hndvd, zero_add, ih hlo' hlt]

lemma theta_sub_half_le_log_sqfreePart_factorial (c : ℕ) :
    Chebyshev.theta (c : ℝ) - Chebyshev.theta ((c : ℝ) / 2) ≤
      Real.log (sqfreePart c.factorial : ℝ) := by
  have hfl : ⌊(c : ℝ) / 2⌋₊ = c / 2 := by
    rw [Nat.floor_eq_iff (by positivity)]
    constructor
    · have : 2 * (c / 2) ≤ c := Nat.mul_div_le c 2
      have : (2 : ℝ) * ((c / 2 : ℕ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast this
      linarith
    · have : c < 2 * (c / 2 + 1) := by omega
      have : (c : ℝ) < 2 * (((c / 2 : ℕ) : ℝ) + 1) := by exact_mod_cast this
      linarith
  let Q := (Finset.Icc 1 c).filter (fun p => p.Prime ∧ c / 2 < p)
  have hdiff : Chebyshev.theta (c : ℝ) - Chebyshev.theta ((c : ℝ) / 2) =
      ∑ p ∈ Q, Real.log (p : ℝ) := by
    rw [theta_eq_sum_ite, theta_eq_sum_ite, Nat.floor_natCast, hfl]
    have hsplit : Finset.Ioc 0 c = Finset.Ioc 0 (c / 2) ∪ Finset.Ioc (c / 2) c := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Ioc 0 (c / 2)) (Finset.Ioc (c / 2) c) := by
      rw [Finset.disjoint_left]; intro k h1 h2
      simp only [Finset.mem_Ioc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
    have heq : Finset.Ioc (c / 2) c = (Finset.Icc 1 c).filter (fun p => c / 2 < p) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_filter, Finset.mem_Icc]; omega
    rw [heq, Finset.sum_filter, show ∑ p ∈ Q, Real.log (p : ℝ) =
      ∑ p ∈ Finset.Icc 1 c, if p.Prime ∧ c / 2 < p then Real.log (p : ℝ) else 0 from Finset.sum_filter ..]
    apply Finset.sum_congr rfl
    intro k _
    by_cases h1 : c / 2 < k <;> by_cases h2 : k.Prime <;> simp [h1, h2]
  have hdvd : Q.prod id ∣ sqfreePart c.factorial := by
    apply nat_prod_primes_dvd' (fun p hp => (Finset.mem_filter.mp hp).2.1)
    intro p hp
    have hm := Finset.mem_filter.mp hp
    have hpp := hm.2.1
    have hpc := (Finset.mem_Icc.mp hm.1).2
    have hvp := factorization_factorial_eq_one_of_half_lt hpp hm.2.2 hpc
    rw [← Nat.factorization_le_iff_dvd hpp.ne_zero (sqfreePart_ne_zero _)]
    intro q
    rw [hpp.factorization, Finsupp.single_apply, sqfreePart_factorization]
    by_cases hq : p = q
    · subst q
      have hmem : p ∈ c.factorial.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hpp, hpp.dvd_factorial.mpr hpc, Nat.factorial_ne_zero c⟩
      simp [hmem, hvp]
    · simp [hq]
  have hQ_pos : (0 : ℝ) < ((Q.prod id : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.1.pos)
  have hle : ((Q.prod id : ℕ) : ℝ) ≤ (sqfreePart c.factorial : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (sqfreePart_pos _) hdvd
  rw [hdiff]
  have hlog_eq : ∑ p ∈ Q, Real.log (p : ℝ) = Real.log ((Q.prod id : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod fun p hp => by
      simpa only [id_eq] using (show (p : ℝ) ≠ 0 by exact_mod_cast (Finset.mem_filter.mp hp).2.1.ne_zero)]
    simp only [id_eq]
  rw [hlog_eq]
  exact Real.log_le_log hQ_pos hle

lemma descFactorial_pos {m ℓ : ℕ} (h : ℓ ≤ m) : 0 < m.descFactorial ℓ := by
  rw [Nat.descFactorial_eq_prod_range]
  exact Finset.prod_pos fun i hi => by have := Finset.mem_range.mp hi; omega

lemma descFactorial_le_pow (m ℓ : ℕ) : m.descFactorial ℓ ≤ m ^ ℓ := by
  rw [Nat.descFactorial_eq_prod_range]
  calc (Finset.range ℓ).prod (fun i => m - i)
      ≤ (Finset.range ℓ).prod (fun _ => m) := Finset.prod_le_prod fun i _ => Nat.sub_le m i
    _ = m ^ ℓ := by rw [Finset.prod_const, Finset.card_range]

lemma descFactorial_mul_factor_erase {m ℓ j : ℕ} (hj : j < ℓ) :
    m.descFactorial ℓ = (m - j) * ((Finset.range ℓ).erase j).prod (fun i => m - i) := by
  rw [Nat.descFactorial_eq_prod_range, Finset.mul_prod_erase _ _ (Finset.mem_range.mpr hj)]

lemma not_dvd_descFactorial_of_lt {m ℓ q : ℕ} (hq : q.Prime) (hℓ : ℓ ≤ m) (hmq : m < q) :
    ¬ q ∣ m.descFactorial ℓ := by
  rw [Nat.descFactorial_eq_prod_range]
  intro hdvd
  rcases prime_dvd_finset_prod' hq hdvd with ⟨i, hi, hdi⟩
  have him : 0 < m - i := by have := Finset.mem_range.mp hi; omega
  have hle := Nat.le_of_dvd him hdi
  omega

lemma factorization_descFactorial_eq_one_of_half_lt {m ℓ q : ℕ} (hq : q.Prime)
    (hℓ : ℓ ≤ m) (hhalf : m / 2 < q) (hlo : m - ℓ < q) (hhi : q ≤ m) :
    (m.descFactorial ℓ).factorization q = 1 := by
  rw [Nat.descFactorial_eq_prod_range]
  have hne : ∀ i ∈ Finset.range ℓ, m - i ≠ 0 := fun i hi => by
    have := Finset.mem_range.mp hi; omega
  rw [Nat.factorization_prod hne, finsupp_sum_apply']
  rw [Finset.sum_eq_single (m - q)]
  · rw [show m - (m - q) = q by omega, hq.factorization_self]
  · intro i hi hne_i
    have hi_lt := Finset.mem_range.mp hi
    apply Nat.factorization_eq_zero_of_not_dvd
    rintro ⟨t, ht⟩
    have h2q : m < 2 * q := by omega
    rcases t with _ | _ | t'
    · simp at ht; omega
    · omega
    · have hle : m - i ≤ m := Nat.sub_le m i; nlinarith only [ht, h2q, hle]
  · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

lemma factorization_descFactorial_at_top_prime {n ℓ p : ℕ} (hp : p.Prime)
    (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ ≤ n) (hℓp : ℓ ≤ p) (hvp : n.factorization p = 1) :
    (n.descFactorial ℓ).factorization p = 1 := by
  have hpn : p ∣ n := (hp.dvd_iff_one_le_factorization (by omega)).mpr (by omega)
  rw [Nat.descFactorial_eq_prod_range]
  have hne : ∀ i ∈ Finset.range ℓ, n - i ≠ 0 := fun i hi => by
    have := Finset.mem_range.mp hi; omega
  rw [Nat.factorization_prod hne, finsupp_sum_apply']
  rw [Finset.sum_eq_single 0]
  · simpa only [Nat.sub_zero] using hvp
  · intro i hi hi0
    have hi_lt := Finset.mem_range.mp hi
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hpi
    have hdvd_i : p ∣ i := by
      have hsub := Nat.dvd_sub hpn hpi
      rwa [show n - (n - i) = i by omega] at hsub
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hi0) hdvd_i
    omega
  · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-- Upper bound `theta(u) - theta(v) <= log B` when every prime in `(v, u]` divides `B > 0`. -/
lemma theta_sub_le_log_of_primes_dvd {u v B : ℕ} (hvu : v ≤ u) (hB : 0 < B)
    (hdvd : ∀ q : ℕ, q.Prime → v < q → q ≤ u → q ∣ B) :
    Chebyshev.theta (u : ℝ) - Chebyshev.theta (v : ℝ) ≤ Real.log (B : ℝ) := by
  let Q := (Finset.Ioc v u).filter Nat.Prime
  have hdiff : Chebyshev.theta (u : ℝ) - Chebyshev.theta (v : ℝ) =
      ∑ q ∈ Q, Real.log (q : ℝ) := by
    rw [theta_eq_sum_ite, theta_eq_sum_ite, Nat.floor_natCast, Nat.floor_natCast]
    have hsplit : Finset.Ioc 0 u = Finset.Ioc 0 v ∪ Finset.Ioc v u := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Ioc 0 v) (Finset.Ioc v u) := by
      rw [Finset.disjoint_left]; intro k h1 h2
      simp only [Finset.mem_Ioc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left, ← Finset.sum_filter]
  have hpdvd : Q.prod id ∣ B :=
    nat_prod_primes_dvd' (fun q hq => (Finset.mem_filter.mp hq).2) (fun q hq => by
      have hm := Finset.mem_filter.mp hq
      have hioc := Finset.mem_Ioc.mp hm.1
      exact hdvd q hm.2 hioc.1 hioc.2)
  have hQpos : (0 : ℝ) < ((Q.prod id : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun q hq => (Finset.mem_filter.mp hq).2.pos)
  have hlog : ∑ q ∈ Q, Real.log (q : ℝ) = Real.log ((Q.prod id : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod fun q hq => by
      simpa only [id_eq] using (show (q : ℝ) ≠ 0 by exact_mod_cast (Finset.mem_filter.mp hq).2.ne_zero)]
    simp only [id_eq]
  rw [hdiff, hlog]
  exact Real.log_le_log hQpos (by exact_mod_cast Nat.le_of_dvd hB hpdvd)

end FactorialAndDesc

section Chains

/-- Erdos-Graham 6-chain witness `F(n) <= 6` for `n = a * p`. -/
theorem exists_six_chain {n a p : ℕ} (h : a * p = n) (ha : 2 ≤ a)
    (hap : a + 1 < p) (hpn : p + 1 < n) :
    ∃ A : Finset ℕ, A.card = 6 ∧ n ∈ A ∧ (∀ x ∈ A, 1 ≤ x ∧ x ≤ n) ∧
      IsSquare (A.prod Nat.factorial) := by
  let A : Finset ℕ := {a - 1, a, p - 1, p, n - 1, n}
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · simp only [A]
    rw [Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_singleton]
  · simp [A]
  · intro x hx
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx
    omega
  · simp only [A]
    rw [Finset.prod_insert (by simp; omega),
      Finset.prod_insert (by simp; omega),
      Finset.prod_insert (by simp; omega),
      Finset.prod_insert (by simp; omega),
      Finset.prod_insert (by simp; omega),
      Finset.prod_singleton]
    have ha_f : a.factorial = a * (a - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
    have hp_f : p.factorial = p * (p - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
    have hn_f : n.factorial = n * (n - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
    refine ⟨n * (a - 1).factorial * (p - 1).factorial * (n - 1).factorial, ?_⟩
    rw [ha_f, hp_f, hn_f]
    rw [← h]; ring

private lemma pair_factorial_eq {u v : ℕ} (huv : u ≤ v) :
    u.factorial * v.factorial = v.descFactorial (v - u) * (u.factorial) ^ 2 := by
  have h := Nat.factorial_mul_descFactorial (show v - u ≤ v by omega)
  rw [show v - (v - u) = u by omega] at h
  calc u.factorial * v.factorial
      = u.factorial * (u.factorial * v.descFactorial (v - u)) := by rw [h]
    _ = v.descFactorial (v - u) * (u.factorial) ^ 2 := by ring

/-- Convert a square factorial product chain of size `k in {2, 3, 4, 5}` ending at `n`
into falling-factorial equations. -/
theorem chain_classification {n k : ℕ} (hk2 : 2 ≤ k) (hk5 : k ≤ 5) (A : Finset ℕ)
    (hcard : A.card = k) (hn : n ∈ A) (hbound : ∀ x ∈ A, 1 ≤ x ∧ x ≤ n)
    (hsq : IsSquare (A.prod Nat.factorial)) :
    (∃ ℓ₁ : ℕ, 1 ≤ ℓ₁ ∧ ℓ₁ < n ∧ IsSquare (n.descFactorial ℓ₁)) ∨
    (∃ ℓ₁ c : ℕ, 1 ≤ ℓ₁ ∧ ℓ₁ < n ∧ 1 ≤ c ∧ c < n - ℓ₁ ∧
      IsSquare (n.descFactorial ℓ₁ * c.factorial)) ∨
    (∃ ℓ₁ m ℓ₂ c : ℕ, 1 ≤ ℓ₁ ∧ 1 ≤ ℓ₂ ∧ ℓ₁ < n ∧ ℓ₂ < m ∧ c < m - ℓ₂ ∧ m < n - ℓ₁ ∧
      IsSquare (n.descFactorial ℓ₁ * m.descFactorial ℓ₂ * c.factorial)) := by
  let l : List ℕ := A.sort
  have hlen : l.length = k := by rw [Finset.length_sort, hcard]
  have hsorted : l.Pairwise (· < ·) := (A.sortedLT_sort).pairwise
  have hnodup : l.Nodup := A.sort_nodup (· ≤ ·)
  have hmem : ∀ x, x ∈ l ↔ x ∈ A := fun x => Finset.mem_sort (s := A) (r := (· ≤ ·))
  have hprod : (l.map Nat.factorial).prod = A.prod Nat.factorial := by
    have hto : l.toFinset = A := by ext x; simp [hmem]
    rw [← hto, List.prod_toFinset _ hnodup]
  rw [← hprod] at hsq
  have hmax_last : ∀ (ys : List ℕ) (z : ℕ), l = ys ++ [z] → z = n := by
    intro ys z heq
    have hzA : z ∈ A := (hmem z).mp (by rw [heq]; simp)
    have hzn : z ≤ n := (hbound z hzA).2
    have hnl : n ∈ ys ++ [z] := heq ▸ (hmem n).mpr hn
    rw [List.mem_append, List.mem_singleton] at hnl
    rcases hnl with hnys | rfl
    · rw [heq] at hsorted
      have hlt : n < z := (List.pairwise_append.mp hsorted).2.2 n hnys z (by simp)
      omega
    · rfl
  rcases l with _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | ⟨x₄, _ | ⟨x₅, lrest⟩⟩⟩⟩⟩
  · simp at hlen; omega
  · simp at hlen; omega
  · -- k = 2: [x₁, x₂]
    have hx₂ : x₂ = n := hmax_last [x₁] x₂ rfl
    subst x₂
    have h12 : x₁ < n := by
      have := List.pairwise_cons.mp hsorted
      exact this.1 n (by simp)
    have hx₁1 : 1 ≤ x₁ := (hbound x₁ ((hmem x₁).mp (by simp))).1
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hsq
    rw [pair_factorial_eq h12.le] at hsq
    exact Or.inl ⟨n - x₁, by omega, by omega,
      isSquare_cancel_sq (Nat.factorial_pos x₁) hsq⟩
  · -- k = 3: [x₁, x₂, x₃]
    have hx₃ : x₃ = n := hmax_last [x₁, x₂] x₃ rfl
    subst x₃
    have h12 : x₁ < x₂ := (List.pairwise_cons.mp hsorted).1 x₂ (by simp)
    have h23 : x₂ < n := (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 n (by simp)
    have hx₁1 : 1 ≤ x₁ := (hbound x₁ ((hmem x₁).mp (by simp))).1
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hsq
    have hre : x₁.factorial * (x₂.factorial * n.factorial) =
        (n.descFactorial (n - x₂) * x₁.factorial) * (x₂.factorial) ^ 2 := by
      rw [pair_factorial_eq h23.le]; ring
    rw [hre] at hsq
    exact Or.inr (Or.inl ⟨n - x₂, x₁, by omega, by omega, hx₁1, by omega,
      isSquare_cancel_sq (Nat.factorial_pos x₂) hsq⟩)
  · -- k = 4: [x₁, x₂, x₃, x₄]
    have hx₄ : x₄ = n := hmax_last [x₁, x₂, x₃] x₄ rfl
    subst x₄
    have hs1 := List.pairwise_cons.mp hsorted
    have hs2 := List.pairwise_cons.mp hs1.2
    have hs3 := List.pairwise_cons.mp hs2.2
    have h12 : x₁ < x₂ := hs1.1 x₂ (by simp)
    have h23 : x₂ < x₃ := hs2.1 x₃ (by simp)
    have h34 : x₃ < n := hs3.1 n (by simp)
    have hx₁1 : 1 ≤ x₁ := (hbound x₁ ((hmem x₁).mp (by simp))).1
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hsq
    have hre : x₁.factorial * (x₂.factorial * (x₃.factorial * n.factorial)) =
        (n.descFactorial (n - x₃) * x₂.descFactorial (x₂ - x₁) * (0 : ℕ).factorial) *
          (x₁.factorial * x₃.factorial) ^ 2 := by
      rw [← mul_assoc x₁.factorial x₂.factorial, pair_factorial_eq h12.le,
        pair_factorial_eq h34.le, Nat.factorial_zero, mul_one]
      ring
    rw [hre] at hsq
    exact Or.inr (Or.inr ⟨n - x₃, x₂, x₂ - x₁, 0, by omega, by omega, by omega, by omega,
      by omega, by omega,
      isSquare_cancel_sq (Nat.mul_pos (Nat.factorial_pos x₁) (Nat.factorial_pos x₃)) hsq⟩)
  · -- k = 5: [x₁, x₂, x₃, x₄, x₅]
    have hnil : lrest = [] := by
      have : lrest.length = 0 := by simp at hlen; omega
      exact List.eq_nil_of_length_eq_zero this
    subst hnil
    have hx₅ : x₅ = n := hmax_last [x₁, x₂, x₃, x₄] x₅ rfl
    subst x₅
    have hs1 := List.pairwise_cons.mp hsorted
    have hs2 := List.pairwise_cons.mp hs1.2
    have hs3 := List.pairwise_cons.mp hs2.2
    have hs4 := List.pairwise_cons.mp hs3.2
    have h12 : x₁ < x₂ := hs1.1 x₂ (by simp)
    have h23 : x₂ < x₃ := hs2.1 x₃ (by simp)
    have h34 : x₃ < x₄ := hs3.1 x₄ (by simp)
    have h45 : x₄ < n := hs4.1 n (by simp)
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hsq
    have hre : x₁.factorial * (x₂.factorial * (x₃.factorial * (x₄.factorial * n.factorial))) =
        (n.descFactorial (n - x₄) * x₃.descFactorial (x₃ - x₂) * x₁.factorial) *
          (x₂.factorial * x₄.factorial) ^ 2 := by
      have hp1 := pair_factorial_eq h23.le
      have hp2 := pair_factorial_eq h45.le
      calc x₁.factorial * (x₂.factorial * (x₃.factorial * (x₄.factorial * n.factorial)))
          = x₁.factorial * ((x₂.factorial * x₃.factorial) * (x₄.factorial * n.factorial)) := by ring
        _ = x₁.factorial * ((x₃.descFactorial (x₃ - x₂) * x₂.factorial ^ 2) *
              (n.descFactorial (n - x₄) * x₄.factorial ^ 2)) := by rw [hp1, hp2]
        _ = _ := by ring
    rw [hre] at hsq
    exact Or.inr (Or.inr ⟨n - x₄, x₃, x₃ - x₂, x₁, by omega, by omega, by omega, by omega,
      by omega, by omega,
      isSquare_cancel_sq (Nat.mul_pos (Nat.factorial_pos x₂) (Nat.factorial_pos x₄)) hsq⟩)

end Chains

end Conjectures.Erdos.P374Aux
