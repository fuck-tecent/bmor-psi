import Mathlib
import Conjectures.Goldbach.AlpogeAquilaHingeSmallFactorBoundedRank.Primes
import Conjectures.Goldbach.AlpogeAquilaHingeSmallFactorBoundedRank.Selberg
import Conjectures.Goldbach.AlpogeAquilaIntegratedHingeHighRankTail.Defs

namespace Conjectures.Goldbach.AlpogeAquilaHighRank

open Finset
open AlpogeAquilaHingeAux
  (oddEuler oddEuler_ge_one oddEuler_pos oddEuler_le_mul oddEuler_le_Sfun
    sum_log_div_prime_le_real selberg_two_form_upper)
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_le_log vonMangoldt_apply)

/-! ## Section 1: Multiplicative decomposition and polynomial bound -/

private lemma mult_prod_prime_pow (g : ℕ → ℝ) (hg1 : g 1 = 1)
    (hg_mul : ∀ a b : ℕ, Nat.Coprime a b → g (a * b) = g a * g b)
    (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (e : ℕ → ℕ) :
    g (∏ p ∈ s, p ^ e p) = ∏ p ∈ s, g (p ^ e p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hg1]
  | @insert p s hp ih =>
    have hp_pr := hs p (mem_insert_self p s)
    have hs' : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime (p ^ e p) (∏ q ∈ s, q ^ e q) :=
      Nat.Coprime.prod_right fun q hq =>
        ((Nat.coprime_primes hp_pr (hs' q hq)).mpr fun h => hp (h ▸ hq)).pow _ _
    rw [prod_insert hp, prod_insert hp, hg_mul _ _ hcop, ih hs']

private lemma prod_primeFactors_pow_eq {n : ℕ} (hn : 1 ≤ n) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  have h1 := Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)
  rwa [Finsupp.prod, Nat.support_factorization] at h1

private lemma mult_eq_prod_primeFactors (g : ℕ → ℝ) (hg1 : g 1 = 1)
    (hg_mul : ∀ a b : ℕ, Nat.Coprime a b → g (a * b) = g a * g b)
    {n : ℕ} (hn : 1 ≤ n) :
    g n = ∏ p ∈ n.primeFactors, g (p ^ n.factorization p) := by
  conv_lhs => rw [← prod_primeFactors_pow_eq hn]
  exact mult_prod_prime_pow g hg1 hg_mul n.primeFactors
    (fun _ hp => Nat.prime_of_mem_primeFactors hp) n.factorization

private lemma factorization_pos_of_mem {n p : ℕ} (hp : p ∈ n.primeFactors) :
    1 ≤ n.factorization p := by
  have hmem : p ∈ n.factorization.support := by rwa [Nat.support_factorization]
  exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)

private lemma mult_nonneg (g : ℕ → ℝ) (hg1 : g 1 = 1)
    (hg_mul : ∀ a b : ℕ, Nat.Coprime a b → g (a * b) = g a * g b)
    (hg_pp : ∀ p e : ℕ, Nat.Prime p → 1 ≤ e →
      0 ≤ g (p ^ e) ∧ g (p ^ e) ≤ 16 * ((51 / 50 : ℝ) ^ e))
    {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ g n := by
  rw [mult_eq_prod_primeFactors g hg1 hg_mul hn]
  exact prod_nonneg fun p hp =>
    (hg_pp p (n.factorization p) (Nat.prime_of_mem_primeFactors hp)
      (factorization_pos_of_mem hp)).1

private lemma mult_le_omega_Omega (g : ℕ → ℝ) (hg1 : g 1 = 1)
    (hg_mul : ∀ a b : ℕ, Nat.Coprime a b → g (a * b) = g a * g b)
    (hg_pp : ∀ p e : ℕ, Nat.Prime p → 1 ≤ e →
      0 ≤ g (p ^ e) ∧ g (p ^ e) ≤ 16 * ((51 / 50 : ℝ) ^ e))
    {n : ℕ} (hn : 1 ≤ n) :
    g n ≤ (16 : ℝ) ^ n.primeFactors.card *
      (51 / 50 : ℝ) ^ (∑ p ∈ n.primeFactors, n.factorization p) := by
  rw [mult_eq_prod_primeFactors g hg1 hg_mul hn]
  calc
    ∏ p ∈ n.primeFactors, g (p ^ n.factorization p)
        ≤ ∏ p ∈ n.primeFactors, (16 * (51 / 50 : ℝ) ^ n.factorization p) :=
          prod_le_prod₀
            (fun p hp => (hg_pp p _ (Nat.prime_of_mem_primeFactors hp)
              (factorization_pos_of_mem hp)).1)
            (fun p hp => (hg_pp p _ (Nat.prime_of_mem_primeFactors hp)
              (factorization_pos_of_mem hp)).2)
    _ = (16 : ℝ) ^ n.primeFactors.card *
          (51 / 50 : ℝ) ^ (∑ p ∈ n.primeFactors, n.factorization p) := by
          rw [prod_mul_distrib, prod_const, prod_pow_eq_pow_sum]

private lemma fiftyone_div_fifty_pow_100_le : (51 / 50 : ℝ) ^ (100 : ℕ) ≤ 8 := by
  have h1 : (51 / 50 : ℝ) ^ (10 : ℕ) ≤ 61 / 50 := by norm_num
  have h2 : (61 / 50 : ℝ) ^ (5 : ℕ) ≤ 271 / 100 := by norm_num
  have h3 : (271 / 100 : ℝ) ^ (2 : ℕ) ≤ 8 := by norm_num
  calc
    (51 / 50 : ℝ) ^ (100 : ℕ) = (((51 / 50 : ℝ) ^ (10 : ℕ)) ^ (5 : ℕ)) ^ (2 : ℕ) := by ring
    _ ≤ ((61 / 50 : ℝ) ^ (5 : ℕ)) ^ (2 : ℕ) := by gcongr
    _ ≤ (271 / 100 : ℝ) ^ (2 : ℕ) := by gcongr
    _ ≤ 8 := h3

private def P0Const : ℕ := 16 ^ 100

theorem mult_le_rpow :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : ℕ → ℝ) (n : ℕ), 1 ≤ n →
      g 1 = 1 →
      (∀ a b : ℕ, Nat.Coprime a b → g (a * b) = g a * g b) →
      (∀ p e : ℕ, Nat.Prime p → 1 ≤ e →
        0 ≤ g (p ^ e) ∧ g (p ^ e) ≤ 16 * ((51 / 50 : ℝ) ^ e)) →
      0 ≤ g n ∧ g n ≤ C * (n : ℝ) ^ (4 / 100 : ℝ) := by
  classical
  refine ⟨(16 : ℝ) ^ P0Const, by positivity, fun g n hn hg1 hg_mul hg_pp => ?_⟩
  refine ⟨mult_nonneg g hg1 hg_mul hg_pp hn, ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let Ω : ℕ := ∑ p ∈ n.primeFactors, n.factorization p
  have h2Ω : 2 ^ Ω ≤ n := by
    calc
      2 ^ Ω = ∏ p ∈ n.primeFactors, 2 ^ n.factorization p := by rw [prod_pow_eq_pow_sum]
      _ ≤ ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
        prod_le_prod fun p hp =>
          Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _
      _ = n := prod_primeFactors_pow_eq hn
  have hpart1 : (51 / 50 : ℝ) ^ Ω ≤ (n : ℝ) ^ (3 / 100 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (by norm_num : (100 : ℕ) ≠ 0) (by positivity) ?_
    have hrhs : ((n : ℝ) ^ (3 / 100 : ℝ)) ^ (100 : ℕ) = (n : ℝ) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    rw [hrhs]
    calc
      ((51 / 50 : ℝ) ^ Ω) ^ (100 : ℕ) = ((51 / 50 : ℝ) ^ (100 : ℕ)) ^ Ω := by
        rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ (8 : ℝ) ^ Ω := pow_le_pow_left₀ (by positivity) fiftyone_div_fifty_pow_100_le Ω
      _ = ((2 ^ Ω : ℕ) : ℝ) ^ (3 : ℕ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ (n : ℝ) ^ (3 : ℕ) := pow_le_pow_left₀ (by positivity) (by exact_mod_cast h2Ω) 3
  let s_small := n.primeFactors.filter (fun p => p < P0Const)
  let s_large := n.primeFactors.filter (fun p => ¬ p < P0Const)
  have hcard_split : n.primeFactors.card = s_small.card + s_large.card :=
    (card_filter_add_card_filter_not (s := n.primeFactors) (p := fun p => p < P0Const)).symm
  have hsmall_card : s_small.card ≤ P0Const :=
    (card_le_card fun p hp => mem_range.mpr (mem_filter.mp hp).2).trans (by rw [card_range])
  have hlarge_le : (16 : ℝ) ^ s_large.card ≤ (n : ℝ) ^ (1 / 100 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (by norm_num : (100 : ℕ) ≠ 0) (by positivity) ?_
    have hrhs : ((n : ℝ) ^ (1 / 100 : ℝ)) ^ (100 : ℕ) = (n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    rw [hrhs]
    have hprod_le : ∏ p ∈ s_large, p ≤ n := by
      calc
        ∏ p ∈ s_large, p ≤ ∏ p ∈ n.primeFactors, p :=
          prod_le_prod_of_subset_of_one_le (filter_subset _ _) fun p hp _ =>
            (Nat.prime_of_mem_primeFactors hp).one_lt.le
        _ ≤ ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
          prod_le_prod fun p hp =>
            Nat.le_self_pow (by have := factorization_pos_of_mem hp; omega) p
        _ = n := prod_primeFactors_pow_eq hn
    have hP0_cast : ((16 : ℝ) ^ (100 : ℕ)) = (P0Const : ℝ) := by
      unfold P0Const
      rw [Nat.cast_pow, Nat.cast_ofNat]
    calc
      ((16 : ℝ) ^ s_large.card) ^ (100 : ℕ) = ((P0Const : ℝ)) ^ s_large.card := by
        rw [← pow_mul, mul_comm, pow_mul, hP0_cast]
      _ = ∏ _p ∈ s_large, (P0Const : ℝ) := (prod_const _).symm
      _ ≤ ∏ p ∈ s_large, (p : ℝ) :=
        prod_le_prod₀ (fun _ _ => by positivity) fun p hp =>
          by exact_mod_cast not_lt.mp (mem_filter.mp hp).2
      _ = ((∏ p ∈ s_large, p : ℕ) : ℝ) := (Nat.cast_prod _ _).symm
      _ ≤ (n : ℝ) := by exact_mod_cast hprod_le
  have hpart2 : (16 : ℝ) ^ n.primeFactors.card ≤ (16 : ℝ) ^ P0Const * (n : ℝ) ^ (1 / 100 : ℝ) := by
    rw [hcard_split, pow_add]
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hsmall_card) hlarge_le
      (by positivity) (by positivity)
  have h13 : (n : ℝ) ^ (1 / 100 : ℝ) * (n : ℝ) ^ (3 / 100 : ℝ) = (n : ℝ) ^ (4 / 100 : ℝ) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  calc
    g n ≤ (16 : ℝ) ^ n.primeFactors.card * (51 / 50 : ℝ) ^ Ω :=
      mult_le_omega_Omega g hg1 hg_mul hg_pp hn
    _ ≤ ((16 : ℝ) ^ P0Const * (n : ℝ) ^ (1 / 100 : ℝ)) * (n : ℝ) ^ (3 / 100 : ℝ) :=
      mul_le_mul hpart2 hpart1 (by positivity) (by positivity)
    _ = (16 : ℝ) ^ P0Const * ((n : ℝ) ^ (1 / 100 : ℝ) * (n : ℝ) ^ (3 / 100 : ℝ)) := by ring
    _ = (16 : ℝ) ^ P0Const * (n : ℝ) ^ (4 / 100 : ℝ) := by rw [h13]

private lemma mult_le_seventeen_pow_of_min_prime (g : ℕ → ℝ) (hg1 : g 1 = 1)
    (hg_mul : ∀ a b : ℕ, Nat.Coprime a b → g (a * b) = g a * g b)
    (hg_pp : ∀ p e : ℕ, Nat.Prime p → 1 ≤ e →
      0 ≤ g (p ^ e) ∧ g (p ^ e) ≤ 16 * ((51 / 50 : ℝ) ^ e))
    {N b k : ℕ} (hN : 2 ≤ N) (hb1 : 1 ≤ b) (hbN : b < N) (hk : 1 ≤ k)
    (hmin : ∀ q ∈ b.primeFactors, (N : ℝ) ^ (1 / (k : ℝ)) < (q : ℝ)) :
    g b ≤ (17 : ℝ) ^ (k - 1) := by
  let Ω : ℕ := ∑ q ∈ b.primeFactors, b.factorization q
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hX_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / (k : ℝ)) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by positivity)
  have hΩ_lt : Ω < k := by
    by_contra hge
    have hkΩ : k ≤ Ω := not_lt.mp hge
    have h1 : (N : ℝ) = ((N : ℝ) ^ (1 / (k : ℝ))) ^ k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
      have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      field_simp [hk0]; simp
    have h3 : ((N : ℝ) ^ (1 / (k : ℝ))) ^ Ω ≤ (b : ℝ) := by
      calc
        ((N : ℝ) ^ (1 / (k : ℝ))) ^ Ω
            = ∏ q ∈ b.primeFactors, ((N : ℝ) ^ (1 / (k : ℝ))) ^ b.factorization q := by
              rw [prod_pow_eq_pow_sum]
        _ ≤ ∏ q ∈ b.primeFactors, (q : ℝ) ^ b.factorization q :=
              prod_le_prod₀ (fun _ _ => by positivity) fun q hq =>
                pow_le_pow_left₀ (by positivity) (hmin q hq).le _
        _ = ((∏ q ∈ b.primeFactors, q ^ b.factorization q : ℕ) : ℝ) := by
              simp [Nat.cast_prod, Nat.cast_pow]
        _ = (b : ℝ) := by rw [prod_primeFactors_pow_eq hb1]
    have h2 := pow_le_pow_right₀ hX_ge1 hkΩ
    have hbN_R : (b : ℝ) < (N : ℝ) := by exact_mod_cast hbN
    linarith
  have hω_le_Ω : b.primeFactors.card ≤ Ω := by
    calc
      b.primeFactors.card = ∑ _q ∈ b.primeFactors, 1 := by simp
      _ ≤ ∑ q ∈ b.primeFactors, b.factorization q :=
        sum_le_sum fun _ hq => factorization_pos_of_mem hq
  calc
    g b ≤ (16 : ℝ) ^ b.primeFactors.card * (51 / 50 : ℝ) ^ Ω :=
      mult_le_omega_Omega g hg1 hg_mul hg_pp hb1
    _ ≤ (16 : ℝ) ^ Ω * (51 / 50 : ℝ) ^ Ω :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hω_le_Ω) (by positivity)
    _ = (16 * (51 / 50 : ℝ)) ^ Ω := (mul_pow _ _ _).symm
    _ ≤ (17 : ℝ) ^ Ω := pow_le_pow_left₀ (by positivity) (by norm_num) Ω
    _ ≤ (17 : ℝ) ^ (k - 1) := pow_le_pow_right₀ (by norm_num) (by omega)

/-! ## Section 2: Elementary real and Finset inequalities -/

private lemma geom_sum_le_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    ∑ k ∈ range m, r ^ k ≤ (1 - r)⁻¹ := by
  have h1r : 0 < 1 - r := by linarith
  have hmul : (1 - r) * ∑ k ∈ range m, r ^ k = 1 - r ^ m := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, mul_add, ih]; ring
  have hrm : 0 ≤ r ^ m := pow_nonneg hr0 m
  rw [← one_div, le_div_iff₀' h1r]
  linarith

private lemma exp_sub_one_le_mul_exp {x M : ℝ} (hx0 : 0 ≤ x) (hxM : x ≤ M) :
    Real.exp x - 1 ≤ x * Real.exp M := by
  have h1 := Real.add_one_le_exp (-x)
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
  have h3 : Real.exp x - 1 ≤ x * Real.exp x := by linarith
  exact h3.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hxM) hx0)

private lemma rpow_neg_nine_fifths_le_diff {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) ^ (-9 / 5 : ℝ) ≤
      2 * (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
  set u := Real.sqrt ((k - 1 : ℕ) : ℝ)
  set v := Real.sqrt (k : ℝ)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hkm1_pos
  have hv_pos : 0 < v := Real.sqrt_pos.mpr hk_pos
  have hu_sq : u ^ 2 = (k : ℝ) - 1 := by
    rw [Real.sq_sqrt hkm1_pos.le, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hv_sq : v ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
  have huv : u ≤ v := Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le k 1)
  have hstep1 : (k : ℝ) ^ (-9 / 5 : ℝ) ≤ (k : ℝ) ^ (-3 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hk_ge1 (by norm_num)
  have hstep2 : (k : ℝ) ^ (-3 / 2 : ℝ) = 1 / v ^ 3 := by
    have hv3 : v ^ 3 = (k : ℝ) ^ (3 / 2 : ℝ) := by
      calc
        v ^ 3 = v ^ 2 * v := by ring
        _ = (k : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ) := by
          rw [hv_sq]; dsimp only [v]; rw [Real.sqrt_eq_rpow]
        _ = (k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
        _ = (k : ℝ) ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add hk_pos]; norm_num
    rw [hv3, one_div, ← Real.rpow_neg hk_pos.le]; norm_num
  have hstep3 : 1 / v ^ 3 ≤ 2 * (1 / u - 1 / v) := by
    have hdiff_sq : (v - u) * (v + u) = 1 := by nlinarith
    have hdiff_eq : 1 / u - 1 / v = (v - u) / (u * v) := by field_simp
    rw [hdiff_eq, div_le_iff₀ (by positivity)]
    have hmul : u * v * (v + u) ≤ 2 * v ^ 3 := by nlinarith
    have hprod : u * v ≤ 2 * (v - u) * v ^ 3 := by
      have : (u * v) * (v + u) ≤ (2 * (v - u) * v ^ 3) * (v + u) := by
        calc
          u * v * (v + u) ≤ 2 * v ^ 3 := hmul
          _ = (2 * (v - u) * v ^ 3) * (v + u) := by
            have := congrArg (fun z => 2 * z * v ^ 3) hdiff_sq; linarith
      nlinarith
    rw [show 2 * ((v - u) / (u * v)) * v ^ 3 = (2 * (v - u) * v ^ 3) / (u * v) by ring,
      le_div_iff₀ (by positivity)]
    linarith
  exact hstep1.trans (hstep2.le.trans hstep3)

private lemma sum_rpow_neg_nine_fifths_le (M : ℕ) :
    ∑ k ∈ Icc 2 M, (k : ℝ) ^ (-9 / 5 : ℝ) ≤ 2 := by
  by_cases hM : M < 2
  · rw [Icc_eq_empty (by omega), sum_empty]; norm_num
  · have htele : ∀ n : ℕ, 1 ≤ n →
        ∑ k ∈ Icc 2 n, (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ)) =
        1 - 1 / Real.sqrt (n : ℝ) := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        by_cases hn0 : n = 0
        · subst hn0; simp
        · rw [sum_Icc_succ_top (by omega : 2 ≤ n + 1), ih (by omega)]
          simp only [Nat.add_sub_cancel]; ring
    calc
      ∑ k ∈ Icc 2 M, (k : ℝ) ^ (-9 / 5 : ℝ)
          ≤ 2 * ∑ k ∈ Icc 2 M, (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ)) := by
            rw [mul_sum]
            exact sum_le_sum fun k hk => rpow_neg_nine_fifths_le_diff (mem_Icc.mp hk).1
      _ = 2 * (1 - 1 / Real.sqrt (M : ℝ)) := by rw [htele M (by omega)]
      _ ≤ 2 := by
            have hnn : 0 ≤ 1 / Real.sqrt (M : ℝ) := by positivity
            linarith

private lemma rpow_mul_log_pow_le_div_log {x α : ℝ} {k : ℕ} (hx : 1 < x) (hα : 0 < α) :
    x ^ (1 - α) * (Real.log x) ^ k ≤
      ((((k + 1 : ℕ) : ℝ) / α) ^ (k + 1)) * (x / Real.log x) := by
  have hx_pos : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos hx
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  set u := (α / ((k + 1 : ℕ) : ℝ)) * Real.log x
  have hpow : u ^ (k + 1) ≤ x ^ α := by
    calc
      u ^ (k + 1) ≤ (Real.exp u) ^ (k + 1) :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp u]) _
      _ = Real.exp (((k + 1 : ℕ) : ℝ) * u) := (Real.exp_nat_mul u (k + 1)).symm
      _ = Real.exp (α * Real.log x) := by congr 1; dsimp only [u]; field_simp [hk_pos.ne']
      _ = x ^ α := by rw [Real.rpow_def_of_pos hx_pos, mul_comm]
  have hlog_pow : (Real.log x) ^ (k + 1) ≤
      ((((k + 1 : ℕ) : ℝ) / α) ^ (k + 1)) * x ^ α := by
    have hinv : ((((k + 1 : ℕ) : ℝ) / α) ^ (k + 1)) * (α / ((k + 1 : ℕ) : ℝ)) ^ (k + 1) = 1 := by
      rw [← mul_pow, show (((k + 1 : ℕ) : ℝ) / α) * (α / ((k + 1 : ℕ) : ℝ)) = 1 by
        field_simp [hα.ne', hk_pos.ne'], one_pow]
    calc
      (Real.log x) ^ (k + 1)
          = ((((k + 1 : ℕ) : ℝ) / α) ^ (k + 1)) * u ^ (k + 1) := by
            dsimp only [u]; rw [mul_pow, ← mul_assoc, hinv, one_mul]
      _ ≤ ((((k + 1 : ℕ) : ℝ) / α) ^ (k + 1)) * x ^ α :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
  rw [mul_div_assoc', le_div_iff₀ hlog_pos]
  calc
    x ^ (1 - α) * (Real.log x) ^ k * Real.log x
        = x ^ (1 - α) * (Real.log x) ^ (k + 1) := by rw [pow_succ, mul_assoc]
    _ ≤ x ^ (1 - α) * (((((k + 1 : ℕ) : ℝ) / α) ^ (k + 1)) * x ^ α) :=
          mul_le_mul_of_nonneg_left hlog_pow (by positivity)
    _ = ((((k + 1 : ℕ) : ℝ) / α) ^ (k + 1)) * (x ^ (1 - α) * x ^ α) := by ring
    _ = ((((k + 1 : ℕ) : ℝ) / α) ^ (k + 1)) * x := by
          rw [← Real.rpow_add hx_pos, sub_add_cancel, Real.rpow_one]

private lemma sq_succ_le_geom (m : ℕ) :
    ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1296 * (18 / 17 : ℝ) ^ m := by
  by_cases hm : m ≤ 35
  · have h1 : ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1296 := by
      have hmR : (m : ℝ) ≤ 35 := by exact_mod_cast hm
      push_cast; nlinarith
    have h2 : (1 : ℝ) ≤ (18 / 17 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    nlinarith
  · refine Nat.le_induction ?_ ?_ m (by omega : 35 ≤ m)
    · have h2 : (1 : ℝ) ≤ (18 / 17 : ℝ) ^ (35 : ℕ) := one_le_pow₀ (by norm_num)
      push_cast; nlinarith
    · intro k hk ih
      have hkR : (35 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hstep : ((k + 1 + 1 : ℕ) : ℝ) ^ 2 ≤ (18 / 17 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2 := by
        push_cast; nlinarith
      calc
        ((k + 1 + 1 : ℕ) : ℝ) ^ 2 ≤ (18 / 17 : ℝ) * (1296 * (18 / 17 : ℝ) ^ k) :=
          hstep.trans (mul_le_mul_of_nonneg_left ih (by norm_num))
        _ = 1296 * (18 / 17 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have hexp1 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
  have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ (2 : ℝ) ^ 2 := by
    rw [← Real.exp_nat_mul]; norm_num; linarith
  have hle : Real.exp (1 / 2 : ℝ) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos (1 / 2 : ℝ)) hle

private lemma nineteen_lt_exp_three : (19 : ℝ) < Real.exp 3 := by
  have h1 : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2 : (19 : ℝ) < (27 / 10 : ℝ) ^ (3 : ℕ) := by norm_num
  have h3 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num : 3 ≠ 0)
  have h4 : (Real.exp 1) ^ (3 : ℕ) = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
  linarith

private lemma floor_rpow_ge_and_log {N : ℕ} {t : ℝ} (hN : 2 ≤ N)
    (hge : 2 ≤ (N : ℝ) ^ (t / 2)) :
    2 ≤ ⌊(N : ℝ) ^ t⌋₊ ∧ (t / 2) * Real.log (N : ℝ) ≤ Real.log (⌊(N : ℝ) ^ t⌋₊ : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set y := (N : ℝ) ^ (t / 2)
  have hy2 : y ^ 2 = (N : ℝ) ^ t := by
    dsimp only [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; congr 1; ring
  have hy_le_fl : y ≤ (⌊(N : ℝ) ^ t⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one ((N : ℝ) ^ t)
    nlinarith
  have h2_le_fl : 2 ≤ ⌊(N : ℝ) ^ t⌋₊ := by
    have : (2 : ℝ) ≤ (⌊(N : ℝ) ^ t⌋₊ : ℝ) := le_trans hge hy_le_fl
    exact_mod_cast this
  have hlog : Real.log y ≤ Real.log (⌊(N : ℝ) ^ t⌋₊ : ℝ) :=
    Real.log_le_log (by linarith) hy_le_fl
  exact ⟨h2_le_fl, by rwa [Real.log_rpow hN_pos] at hlog⟩

private lemma sum_union_le_real {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ s ∪ t, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  rw [← sum_union_inter]
  have hinter : 0 ≤ ∑ x ∈ s ∩ t, f x :=
    sum_nonneg fun x hx => hf x (mem_union_left t (mem_inter.mp hx).1)
  linarith

private lemma sum_biUnion_le_real {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℝ) (hf : ∀ i ∈ s, ∀ a ∈ t i, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i u hiu ih =>
    rw [biUnion_insert, sum_insert hiu]
    have h1 := sum_union_le_real (t i) (u.biUnion t) f fun a ha => by
      rcases mem_union.mp ha with hti | hu
      · exact hf i (mem_insert_self i u) a hti
      · obtain ⟨j, hj, haj⟩ := mem_biUnion.mp hu
        exact hf j (mem_insert_of_mem hj) a haj
    have hih := ih fun j hj a ha => hf j (mem_insert_of_mem hj) a ha
    linarith

/-! ## Section 3: Universal Euler product helper -/

private lemma oddEuler_one : oddEuler 1 = 1 := by simp [oddEuler]

private lemma oddEuler_prime {p : ℕ} (hp : Nat.Prime p) :
    oddEuler p = if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1 := by
  unfold oddEuler
  rw [hp.primeFactors, filter_singleton]
  split_ifs <;> simp

private lemma oddEuler_prime_pow {p e : ℕ} (he : 1 ≤ e) :
    oddEuler (p ^ e) = oddEuler p := by
  unfold oddEuler
  rw [Nat.primeFactors_pow p (by omega : e ≠ 0)]

private lemma oddEuler_mul_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : Nat.Coprime a b) :
    oddEuler (a * b) = oddEuler a * oddEuler b := by
  classical
  unfold oddEuler
  rw [Nat.primeFactors_mul ha hb, filter_union]
  refine prod_union ?_
  rw [disjoint_left]
  intro p hpa hpb
  have hpa' := Nat.mem_primeFactors.mp (mem_filter.mp hpa).1
  have hpb' := Nat.mem_primeFactors.mp (mem_filter.mp hpb).1
  have hdvd : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa'.2.1 hpb'.2.1
  rw [hcop.gcd_eq_one] at hdvd
  exact hpa'.1.not_dvd_one hdvd

private lemma oddEuler_prime_le_two {p : ℕ} (hp : Nat.Prime p) : oddEuler p ≤ 2 := by
  rw [oddEuler_prime hp]
  split_ifs with h
  · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h
    rw [div_le_iff₀ (by linarith)]; linarith
  · norm_num

private lemma oddEuler_prime_sub_one_le {p : ℕ} (hp : Nat.Prime p) :
    oddEuler p - 1 ≤ 3 / (p : ℝ) := by
  rw [oddEuler_prime hp]
  split_ifs with h
  · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h
    have hsub : ((p : ℝ) - 1) / ((p : ℝ) - 2) - 1 = 1 / ((p : ℝ) - 2) := by
      field_simp [(by linarith : (p : ℝ) - 2 ≠ 0)]; ring
    rw [hsub, div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  · have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have : 0 ≤ 3 / (p : ℝ) := by positivity
    linarith

private lemma factorization_le_self {a p : ℕ} (ha : 1 ≤ a) : a.factorization p ≤ a := by
  by_cases h0 : a.factorization p = 0
  · omega
  · have hp_mem : p ∈ a.primeFactors := by
      rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr h0
    have h1 : a.factorization p < 2 ^ a.factorization p := Nat.lt_two_pow_self
    have h2 : 2 ^ a.factorization p ≤ p ^ a.factorization p :=
      Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp_mem).two_le _
    have h3 : p ^ a.factorization p ≤ a := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd a p)
    omega

private lemma sum_mult_le_prod_primes (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (A : ℕ) (F : ℕ → ℝ) (hF1 : F 1 = 1)
    (hF_mul : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → F (a * b) = F a * F b)
    (hF_nn : ∀ n : ℕ, 1 ≤ n → 0 ≤ F n)
    (S : Finset ℕ) (hS_pos : ∀ a ∈ S, 1 ≤ a)
    (hS_supp : ∀ a ∈ S, a.primeFactors ⊆ P)
    (hS_exp : ∀ a ∈ S, ∀ p ∈ P, a.factorization p ≤ A) :
    ∑ a ∈ S, F a ≤ ∏ p ∈ P, ∑ e ∈ range (A + 1), F (p ^ e) := by
  classical
  induction P using Finset.induction_on generalizing S with
  | empty =>
    have hsub : S ⊆ {1} := fun a ha => mem_singleton.mpr <| by
      have hpf := subset_empty.mp (hS_supp a ha)
      have := prod_primeFactors_pow_eq (hS_pos a ha)
      rw [hpf, prod_empty] at this
      exact this.symm
    calc
      ∑ a ∈ S, F a ≤ ∑ a ∈ ({1} : Finset ℕ), F a :=
        sum_le_sum_of_subset_of_nonneg hsub fun a ha _ => by
          rw [mem_singleton.mp ha]; exact hF_nn 1 le_rfl
      _ = ∏ p ∈ (∅ : Finset ℕ), ∑ e ∈ range (A + 1), F (p ^ e) := by simp [hF1]
  | @insert p P hp ih =>
    have hp_pr := hP p (mem_insert_self p P)
    have hP' : ∀ q ∈ P, Nat.Prime q := fun q hq => hP q (mem_insert_of_mem hq)
    have hpart : ∑ a ∈ S, F a =
        ∑ e ∈ range (A + 1), ∑ a ∈ S.filter (fun a => a.factorization p = e), F a :=
      (sum_fiberwise_of_maps_to (fun a ha =>
        mem_range.mpr (Nat.lt_succ_of_le (hS_exp a ha p (mem_insert_self p P)))) F).symm
    rw [hpart, prod_insert hp, sum_mul]
    refine sum_le_sum fun e _ => ?_
    let Se := S.filter (fun a => a.factorization p = e)
    let Te := Se.image (fun a => a / p ^ e)
    have hpe_pos : 1 ≤ p ^ e := Nat.one_le_pow e p hp_pr.pos
    have hSe_dvd : ∀ a ∈ Se, p ^ e ∣ a := fun a ha =>
      (mem_filter.mp ha).2 ▸ Nat.ordProj_dvd a p
    have hSe_eq : ∀ a ∈ Se, a = p ^ e * (a / p ^ e) := fun a ha =>
      (Nat.mul_div_cancel' (hSe_dvd a ha)).symm
    have hSe_bpos : ∀ a ∈ Se, 1 ≤ a / p ^ e := fun a ha =>
      Nat.div_pos (Nat.le_of_dvd (by have := hS_pos a (mem_filter.mp ha).1; omega) (hSe_dvd a ha))
        hpe_pos
    have hSe_cop : ∀ a ∈ Se, Nat.Coprime (p ^ e) (a / p ^ e) := fun a ha => by
      have ha1 := hS_pos a (mem_filter.mp ha).1
      have hndvd : ¬ p ∣ a / p ^ e := by
        rw [← (mem_filter.mp ha).2]; exact Nat.not_dvd_ordCompl hp_pr (by omega)
      exact (hp_pr.coprime_iff_not_dvd.mpr hndvd).pow_left e
    have hsum_Se : ∑ a ∈ Se, F a = F (p ^ e) * ∑ b ∈ Te, F b := by
      have hstep : ∑ a ∈ Se, F a = ∑ a ∈ Se, F (p ^ e) * F (a / p ^ e) :=
        sum_congr rfl fun a ha => by
          conv_lhs => rw [hSe_eq a ha]
          exact hF_mul _ _ hpe_pos (hSe_bpos a ha) (hSe_cop a ha)
      rw [hstep, ← mul_sum]
      congr 1
      refine (sum_image fun a1 ha1 a2 ha2 hq => ?_).symm
      rw [hSe_eq a1 ha1, hSe_eq a2 ha2, hq]
    rw [hsum_Se]
    refine mul_le_mul_of_nonneg_left (ih hP' Te ?_ ?_ ?_) (hF_nn (p ^ e) hpe_pos)
    · intro b hb; obtain ⟨a, ha, rfl⟩ := mem_image.mp hb; exact hSe_bpos a ha
    · intro b hb q hq
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
      have haS := (mem_filter.mp ha).1
      have ha1 := hS_pos a haS
      have hndvd : ¬ p ∣ a / p ^ e := by
        rw [← (mem_filter.mp ha).2]; exact Nat.not_dvd_ordCompl hp_pr (by omega)
      have hqm := Nat.mem_primeFactors.mp hq
      have hq_ins := hS_supp a haS
        (Nat.mem_primeFactors.mpr ⟨hqm.1, dvd_trans hqm.2.1 (Nat.div_dvd_of_dvd (hSe_dvd a ha)),
          by omega⟩)
      rcases mem_insert.mp hq_ins with rfl | hqP
      · exact False.elim (hndvd hqm.2.1)
      · exact hqP
    · intro b hb q hq
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
      have haS := (mem_filter.mp ha).1
      have ha1 := hS_pos a haS
      have hle := (Nat.factorization_le_iff_dvd (by have := hSe_bpos a ha; omega) (by omega)).mpr
        (Nat.div_dvd_of_dvd (hSe_dvd a ha)) q
      exact hle.trans (hS_exp a haS q (mem_insert_of_mem hq))

private lemma sum_mult_oddEuler_div_le (g : ℕ → ℝ) (hg1 : g 1 = 1)
    (hg_mul : ∀ a b : ℕ, Nat.Coprime a b → g (a * b) = g a * g b)
    (hg_pp : ∀ p e : ℕ, Nat.Prime p → 1 ≤ e →
      0 ≤ g (p ^ e) ∧ g (p ^ e) ≤ 16 * ((51 / 50 : ℝ) ^ e))
    {Y δ M_δ : ℝ} (hY : 1 ≤ Y) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 10)
    (hδM : δ * Real.log Y ≤ M_δ)
    (S_a : Finset ℕ) (hpos : ∀ a ∈ S_a, 1 ≤ a)
    (hsmooth : ∀ a ∈ S_a, ∀ p ∈ a.primeFactors, (p : ℝ) ≤ Y) :
    ∑ a ∈ S_a, g a * oddEuler a * (a : ℝ) ^ (δ - 1) ≤
      Real.exp ((∑ p ∈ (Icc 1 ⌊Y⌋₊).filter Nat.Prime, g p / (p : ℝ)) +
        34 * Real.exp M_δ * (δ * Real.log Y) + 1000) := by
  classical
  let P_Y := (Icc 1 ⌊Y⌋₊).filter Nat.Prime
  let A : ℕ := max 1 (S_a.sup id)
  let F : ℕ → ℝ := fun a => g a * oddEuler a * (a : ℝ) ^ (δ - 1)
  have hF1 : F 1 = 1 := by simp [F, hg1, oddEuler_one]
  have hF_mul : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → F (a * b) = F a * F b := by
    intro a b ha hb hcop; dsimp only [F]
    rw [hg_mul a b hcop, oddEuler_mul_coprime (by omega) (by omega) hcop, Nat.cast_mul,
      Real.mul_rpow (by positivity) (by positivity)]
    ring
  have hF_nn : ∀ n : ℕ, 1 ≤ n → 0 ≤ F n := fun n hn =>
    mul_nonneg (mul_nonneg (mult_nonneg g hg1 hg_mul hg_pp hn) (oddEuler_pos n).le) (by positivity)
  have hP_pr : ∀ p ∈ P_Y, Nat.Prime p := fun _ hp => (mem_filter.mp hp).2
  have hS_supp : ∀ a ∈ S_a, a.primeFactors ⊆ P_Y := fun a ha p hp =>
    mem_filter.mpr ⟨mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).one_lt.le,
      Nat.le_floor (hsmooth a ha p hp)⟩, Nat.prime_of_mem_primeFactors hp⟩
  have hS_exp : ∀ a ∈ S_a, ∀ p ∈ P_Y, a.factorization p ≤ A := fun a ha _ _ =>
    (factorization_le_self (hpos a ha)).trans ((le_sup (f := id) ha).trans (le_max_right 1 _))
  have heuler := sum_mult_le_prod_primes P_Y hP_pr A F hF1 hF_mul hF_nn S_a hpos hS_supp hS_exp
  have hfactor : ∀ p ∈ P_Y,
      ∑ e ∈ range (A + 1), F (p ^ e) ≤
        Real.exp (g p / (p : ℝ) +
          (17 * Real.exp M_δ * δ) * (Real.log (p : ℝ) / (p : ℝ)) +
          191 * (p : ℝ) ^ (-9 / 5 : ℝ)) := by
    intro p hp
    have hp_pr := (mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by linarith
    have hp_leY : (p : ℝ) ≤ Y :=
      (Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hp).1).2).trans (Nat.floor_le (by linarith))
    have hA1 : 1 ≤ A := le_max_left 1 _
    have hsplit : ∑ e ∈ range (A + 1), F (p ^ e) = 1 + F p + ∑ e ∈ Icc 2 A, F (p ^ e) := by
      have hr : range (A + 1) = insert 0 (insert 1 (Icc 2 A)) := by
        ext e; simp only [mem_range, mem_insert, mem_Icc]; omega
      rw [hr, sum_insert (by simp), sum_insert (by simp)]
      simp [pow_zero, pow_one, hF1, add_assoc]
    have hgp_nn : 0 ≤ g p := by simpa using (hg_pp p 1 hp_pr le_rfl).1
    have hgp_le : g p ≤ 17 := by
      have h := (hg_pp p 1 hp_pr le_rfl).2; rw [pow_one, pow_one] at h; linarith
    have hFp_le : F p ≤ g p / (p : ℝ) +
        (17 * Real.exp M_δ * δ) * (Real.log (p : ℝ) / (p : ℝ)) +
        51 * (p : ℝ) ^ (-9 / 5 : ℝ) := by
      have hdecomp : F p = g p / (p : ℝ) +
          g p * ((p : ℝ) ^ δ - 1) / (p : ℝ) +
          g p * (oddEuler p - 1) * (p : ℝ) ^ (δ - 1) := by
        dsimp only [F]; rw [Real.rpow_sub hp_pos, Real.rpow_one]; ring
      rw [hdecomp]
      have hterm2 : g p * ((p : ℝ) ^ δ - 1) / (p : ℝ) ≤
          (17 * Real.exp M_δ * δ) * (Real.log (p : ℝ) / (p : ℝ)) := by
        have hxM : δ * Real.log (p : ℝ) ≤ M_δ :=
          (mul_le_mul_of_nonneg_left (Real.log_le_log hp_pos hp_leY) hδ0).trans hδM
        have hexp_b : (p : ℝ) ^ δ - 1 ≤ (δ * Real.log (p : ℝ)) * Real.exp M_δ := by
          rw [Real.rpow_def_of_pos hp_pos, mul_comm]
          exact exp_sub_one_le_mul_exp (mul_nonneg hδ0 (Real.log_nonneg hp_ge1)) hxM
        have hnn_d : 0 ≤ (p : ℝ) ^ δ - 1 := by linarith [Real.one_le_rpow hp_ge1 hδ0]
        calc
          g p * ((p : ℝ) ^ δ - 1) / (p : ℝ)
              ≤ 17 * ((δ * Real.log (p : ℝ)) * Real.exp M_δ) / (p : ℝ) := by gcongr
          _ = (17 * Real.exp M_δ * δ) * (Real.log (p : ℝ) / (p : ℝ)) := by ring
      have hterm3 : g p * (oddEuler p - 1) * (p : ℝ) ^ (δ - 1) ≤
          51 * (p : ℝ) ^ (-9 / 5 : ℝ) := by
        have hoe_nn : 0 ≤ oddEuler p - 1 := by linarith [oddEuler_ge_one p]
        have hoe_le := oddEuler_prime_sub_one_le hp_pr
        have hrpow_le : (p : ℝ) ^ (δ - 1) ≤ (p : ℝ) ^ (-9 / 10 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hp_ge1 (by linarith)
        have hprod_le : (3 / (p : ℝ)) * (p : ℝ) ^ (-9 / 10 : ℝ) ≤ 3 * (p : ℝ) ^ (-9 / 5 : ℝ) := by
          calc
            (3 / (p : ℝ)) * (p : ℝ) ^ (-9 / 10 : ℝ)
                = 3 * (p : ℝ) ^ (-19 / 10 : ℝ) := by
                  rw [div_eq_mul_inv, ← Real.rpow_neg_one, mul_assoc, ← Real.rpow_add hp_pos]
                  norm_num
            _ ≤ 3 * (p : ℝ) ^ (-9 / 5 : ℝ) :=
                  mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow_of_exponent_le hp_ge1 (by norm_num)) (by norm_num)
        calc
          g p * (oddEuler p - 1) * (p : ℝ) ^ (δ - 1)
              ≤ 17 * (3 / (p : ℝ)) * (p : ℝ) ^ (-9 / 10 : ℝ) := by gcongr
          _ = 17 * ((3 / (p : ℝ)) * (p : ℝ) ^ (-9 / 10 : ℝ)) := by ring
          _ ≤ 17 * (3 * (p : ℝ) ^ (-9 / 5 : ℝ)) :=
                mul_le_mul_of_nonneg_left hprod_le (by norm_num)
          _ = 51 * (p : ℝ) ^ (-9 / 5 : ℝ) := by ring
      linarith
    have hge2_le : ∑ e ∈ Icc 2 A, F (p ^ e) ≤ 140 * (p : ℝ) ^ (-9 / 5 : ℝ) := by
      let r : ℝ := (51 / 50 : ℝ) * (p : ℝ) ^ (-9 / 10 : ℝ)
      have hr0 : 0 ≤ r := by positivity
      have hr_le : r ≤ 3 / 4 := by
        have h2pow : (p : ℝ) ^ (-9 / 10 : ℝ) ≤ (2 : ℝ) ^ (-9 / 10 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by norm_num)
        have h34 : (34 / 25 : ℝ) ≤ (2 : ℝ) ^ (9 / 10 : ℝ) := by
          refine le_of_pow_le_pow_left₀ (by norm_num : (10 : ℕ) ≠ 0) (by positivity) ?_
          have hrhs : ((2 : ℝ) ^ (9 / 10 : ℝ)) ^ (10 : ℕ) = 512 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
          rw [hrhs]
          have hsq : (34 / 25 : ℝ) ^ (2 : ℕ) ≤ 2 := by norm_num
          calc
            (34 / 25 : ℝ) ^ (10 : ℕ) = ((34 / 25 : ℝ) ^ (2 : ℕ)) ^ (5 : ℕ) := by ring
            _ ≤ (2 : ℝ) ^ (5 : ℕ) := pow_le_pow_left₀ (by positivity) hsq 5
            _ ≤ 512 := by norm_num
        have hstep : (51 / 50 : ℝ) * (2 : ℝ) ^ (-9 / 10 : ℝ) ≤ 3 / 4 := by
          rw [show (-9 / 10 : ℝ) = -(9 / 10 : ℝ) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
            ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
          linarith
        exact (mul_le_mul_of_nonneg_left h2pow (by positivity)).trans hstep
      have hterm : ∀ e ∈ Icc 2 A, F (p ^ e) ≤ 32 * r ^ e := by
        intro e he
        have he1 : 1 ≤ e := le_trans (by norm_num) (mem_Icc.mp he).1
        dsimp only [F]
        have hgpe := hg_pp p e hp_pr he1
        have hoe2 : oddEuler (p ^ e) ≤ 2 := by
          rw [oddEuler_prime_pow he1]; exact oddEuler_prime_le_two hp_pr
        have hrpow : ((p ^ e : ℕ) : ℝ) ^ (δ - 1) ≤ ((p : ℝ) ^ (-9 / 10 : ℝ)) ^ e := by
          calc
            ((p ^ e : ℕ) : ℝ) ^ (δ - 1) = ((p : ℝ) ^ (δ - 1)) ^ e := by
              rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le,
                mul_comm, Real.rpow_mul hp_pos.le, Real.rpow_natCast]
            _ ≤ ((p : ℝ) ^ (-9 / 10 : ℝ)) ^ e :=
              pow_le_pow_left₀ (by positivity)
                (Real.rpow_le_rpow_of_exponent_le hp_ge1 (by linarith)) e
        calc
          g (p ^ e) * oddEuler (p ^ e) * ((p ^ e : ℕ) : ℝ) ^ (δ - 1)
              ≤ (16 * (51 / 50 : ℝ) ^ e) * 2 * ((p : ℝ) ^ (-9 / 10 : ℝ)) ^ e :=
                mul_le_mul
                  (mul_le_mul hgpe.2 hoe2 (oddEuler_pos _).le (by positivity))
                  hrpow (by positivity) (by positivity)
          _ = 32 * r ^ e := by dsimp only [r]; rw [mul_pow]; ring
      have hsum_r : ∑ e ∈ Icc 2 A, r ^ e ≤ 4 * r ^ 2 := by
        by_cases hA2 : A < 2
        · rw [Icc_eq_empty (by omega), sum_empty]; positivity
        · have himg : Icc 2 A = (range (A - 1)).image (fun k => k + 2) := by
            ext e; simp only [mem_Icc, mem_image, mem_range]
            exact ⟨fun ⟨h2, hle⟩ => ⟨e - 2, by omega, by omega⟩, fun ⟨k, _, hk⟩ => by omega⟩
          rw [himg, sum_image (fun _ _ _ _ h => by omega)]
          have hshift : ∑ k ∈ range (A - 1), r ^ (k + 2) = r ^ 2 * ∑ k ∈ range (A - 1), r ^ k := by
            rw [mul_sum]; exact sum_congr rfl fun k _ => by rw [pow_add, mul_comm]
          rw [hshift]
          have hinv4 : (1 - r)⁻¹ ≤ 4 := by
            rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
          calc
            r ^ 2 * ∑ k ∈ range (A - 1), r ^ k
                ≤ r ^ 2 * 4 :=
                  mul_le_mul_of_nonneg_left ((geom_sum_le_inv hr0 (by linarith) _).trans hinv4)
                    (by positivity)
            _ = 4 * r ^ 2 := by ring
      have hr2 : 128 * r ^ 2 ≤ 140 * (p : ℝ) ^ (-9 / 5 : ℝ) := by
        have hp_sq : ((p : ℝ) ^ (-9 / 10 : ℝ)) ^ 2 = (p : ℝ) ^ (-9 / 5 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; norm_num
        dsimp only [r]; rw [mul_pow, hp_sq]
        have : 0 ≤ (p : ℝ) ^ (-9 / 5 : ℝ) := by positivity
        nlinarith
      calc
        ∑ e ∈ Icc 2 A, F (p ^ e) ≤ 32 * ∑ e ∈ Icc 2 A, r ^ e := by
          rw [mul_sum]; exact sum_le_sum hterm
        _ ≤ 32 * (4 * r ^ 2) := mul_le_mul_of_nonneg_left hsum_r (by norm_num)
        _ = 128 * r ^ 2 := by ring
        _ ≤ 140 * (p : ℝ) ^ (-9 / 5 : ℝ) := hr2
    rw [hsplit]
    exact (by linarith : 1 + F p + ∑ e ∈ Icc 2 A, F (p ^ e) ≤
      (g p / (p : ℝ) + (17 * Real.exp M_δ * δ) * (Real.log (p : ℝ) / (p : ℝ)) +
        191 * (p : ℝ) ^ (-9 / 5 : ℝ)) + 1).trans (Real.add_one_le_exp _)
  have hprod_le : ∏ p ∈ P_Y, ∑ e ∈ range (A + 1), F (p ^ e) ≤
      Real.exp (∑ p ∈ P_Y,
        (g p / (p : ℝ) + (17 * Real.exp M_δ * δ) * (Real.log (p : ℝ) / (p : ℝ)) +
          191 * (p : ℝ) ^ (-9 / 5 : ℝ))) := by
    rw [Real.exp_sum]
    exact prod_le_prod₀
      (fun p hp => sum_nonneg fun e _ => hF_nn (p ^ e) (Nat.one_le_pow e p (hP_pr p hp).pos))
      hfactor
  have hexp_sum :
      ∑ p ∈ P_Y, (g p / (p : ℝ) + (17 * Real.exp M_δ * δ) * (Real.log (p : ℝ) / (p : ℝ)) +
          191 * (p : ℝ) ^ (-9 / 5 : ℝ)) ≤
      (∑ p ∈ P_Y, g p / (p : ℝ)) + 34 * Real.exp M_δ * (δ * Real.log Y) + 1000 := by
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
    have hlog_term : (17 * Real.exp M_δ * δ) *
        ∑ p ∈ P_Y, Real.log (p : ℝ) / (p : ℝ) ≤ 34 * Real.exp M_δ * (δ * Real.log Y) :=
      (mul_le_mul_of_nonneg_left (sum_log_div_prime_le_real Y hY) (by positivity)).trans
        (by ring_nf; rfl)
    have hrpow_sum : ∑ p ∈ P_Y, (p : ℝ) ^ (-9 / 5 : ℝ) ≤ 2 := by
      have hsub : P_Y ⊆ Icc 2 ⌊Y⌋₊ := fun p hp =>
        mem_Icc.mpr ⟨(mem_filter.mp hp).2.two_le, (mem_Icc.mp (mem_filter.mp hp).1).2⟩
      exact (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
        (sum_rpow_neg_nine_fifths_le ⌊Y⌋₊)
    linarith
  exact heuler.trans (hprod_le.trans (Real.exp_le_exp.mpr hexp_sum))

/-! ## Section 4: Shiu canonical factorization -/

private lemma exists_shiu_split_aux (X : ℝ) (k : ℕ) :
    ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → (a : ℝ) ≤ X →
      (∀ p ∈ a.primeFactors, ∀ q ∈ b.primeFactors, p < q) →
      b.primeFactors.card = k →
      ∃ a' b' : ℕ, a' * b' = a * b ∧ 1 ≤ a' ∧ 1 ≤ b' ∧ Nat.Coprime a' b' ∧ (a' : ℝ) ≤ X ∧
        (b' = 1 ∨
          (1 < b' ∧
            (∀ p ∈ a'.primeFactors, p < b'.minFac) ∧
            (∀ q ∈ b'.primeFactors, b'.minFac ≤ q) ∧
            X < ((a' * b'.minFac ^ b'.factorization b'.minFac : ℕ) : ℝ))) := by
  induction k with
  | zero =>
    intro a b ha hb hcop haX _ hcard
    have hb1 : b = 1 := by
      have := prod_primeFactors_pow_eq hb
      rw [card_eq_zero.mp hcard, prod_empty] at this
      exact this.symm
    exact ⟨a, b, rfl, ha, hb, hcop, haX, Or.inl hb1⟩
  | succ k ih =>
    intro a b ha hb hcop haX hlt hcard
    have hbne1 : b ≠ 1 := fun h1 => by rw [h1, Nat.primeFactors_one, card_empty] at hcard; omega
    let p := b.minFac
    have hp_pr : Nat.Prime p := Nat.minFac_prime hbne1
    have hp_mem : p ∈ b.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp_pr, Nat.minFac_dvd b, by omega⟩
    have ha_lt_p : ∀ r ∈ a.primeFactors, r < p := fun r hr => hlt r hr p hp_mem
    have hp_le_b : ∀ q ∈ b.primeFactors, p ≤ q := fun q hq =>
      Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hq).two_le
        (Nat.dvd_of_mem_primeFactors hq)
    let e := b.factorization p
    by_cases hleX : ((a * p ^ e : ℕ) : ℝ) ≤ X
    · let a1 := a * p ^ e
      let b1 := b / p ^ e
      have hpe_dvd : p ^ e ∣ b := Nat.ordProj_dvd b p
      have hpe_pos : 1 ≤ p ^ e := Nat.one_le_pow e p hp_pr.pos
      have hmul_eq : a1 * b1 = a * b := by
        dsimp only [a1, b1]; rw [mul_assoc, Nat.mul_div_cancel' hpe_dvd]
      have ha1 : 1 ≤ a1 := Nat.mul_pos (by omega) hpe_pos
      have hb1 : 1 ≤ b1 := Nat.div_pos (Nat.le_of_dvd (by omega) hpe_dvd) hpe_pos
      have hp_ndvd_b1 : ¬ p ∣ b1 := Nat.not_dvd_ordCompl hp_pr (by omega)
      have hcop1 : Nat.Coprime a1 b1 :=
        (hcop.coprime_dvd_right (Nat.div_dvd_of_dvd hpe_dvd)).mul_left
          ((hp_pr.coprime_iff_not_dvd.mpr hp_ndvd_b1).pow_left e)
      have hpf_b1 : b1.primeFactors = b.primeFactors.erase p := by
        ext q; simp only [mem_erase, Nat.mem_primeFactors]
        refine ⟨fun ⟨hq_pr, hq_dvd, _⟩ =>
          ⟨fun h => hp_ndvd_b1 (h ▸ hq_dvd), hq_pr,
            dvd_trans hq_dvd (Nat.div_dvd_of_dvd hpe_dvd), by omega⟩,
          fun ⟨hne, hq_pr, hq_dvd, _⟩ => ?_⟩
        have hq_cop := ((Nat.coprime_primes hq_pr hp_pr).mpr hne).pow_right e
        have hq_prod : q ∣ p ^ e * b1 := by rwa [Nat.mul_div_cancel' hpe_dvd]
        exact ⟨hq_pr, hq_cop.dvd_of_dvd_mul_left hq_prod, by omega⟩
      have hcard1 : b1.primeFactors.card = k := by
        rw [hpf_b1, card_erase_of_mem hp_mem, hcard]; omega
      have hlt1 : ∀ r ∈ a1.primeFactors, ∀ q ∈ b1.primeFactors, r < q := by
        intro r hr q hq
        rw [hpf_b1, mem_erase] at hq
        have hp_lt_q := lt_of_le_of_ne (hp_le_b q hq.2) hq.1.symm
        have hr_mem : r ∈ a.primeFactors ∪ (p ^ e).primeFactors := by
          rwa [← Nat.primeFactors_mul (by omega) (by omega)]
        rcases mem_union.mp hr_mem with hra | hrpe
        · exact lt_trans (ha_lt_p r hra) hp_lt_q
        · have h1 := Nat.mem_primeFactors.mp hrpe
          rwa [(Nat.prime_dvd_prime_iff_eq h1.1 hp_pr).mp (h1.1.dvd_of_dvd_pow h1.2.1)]
      obtain ⟨a', b', heq', ha', hb', hcop', haX', hdisj⟩ :=
        ih a1 b1 ha1 hb1 hcop1 hleX hlt1 hcard1
      exact ⟨a', b', heq'.trans hmul_eq, ha', hb', hcop', haX', hdisj⟩
    · exact ⟨a, b, rfl, ha, hb, hcop, haX,
        Or.inr ⟨by omega, ha_lt_p, hp_le_b, not_le.mp hleX⟩⟩

private lemma exists_shiu_split {n : ℕ} (hn : 1 ≤ n) {X : ℝ} (hX : 1 ≤ X) :
    ∃ a b : ℕ, n = a * b ∧ 1 ≤ a ∧ 1 ≤ b ∧ Nat.Coprime a b ∧ (a : ℝ) ≤ X ∧
      (b = 1 ∨
        (1 < b ∧
          (∀ p ∈ a.primeFactors, p < b.minFac) ∧
          (∀ q ∈ b.primeFactors, b.minFac ≤ q) ∧
          X < ((a * b.minFac ^ b.factorization b.minFac : ℕ) : ℝ))) := by
  obtain ⟨a', b', heq, ha', hb', hcop', haX', hdisj⟩ :=
    exists_shiu_split_aux X n.primeFactors.card 1 n le_rfl hn (Nat.coprime_one_left n)
      (by simpa using hX) (by simp) rfl
  exact ⟨a', b', by simpa using heq.symm, ha', hb', hcop', haX', hdisj⟩

/-! ## Section 5: Shared piece helpers and Selberg bounds -/

private noncomputable def targetBound (N : ℕ) (g : ℕ → ℝ) : ℝ :=
  Sfun N * ((N : ℝ) / Real.log (N : ℝ)) *
    Real.exp (∑ p ∈ (Icc 1 N).filter Nat.Prime, g p / (p : ℝ))

private lemma div_log_le_targetBound {N : ℕ} {g : ℕ → ℝ} (hN : 2 ≤ N)
    (hg1 : g 1 = 1) (hg_mul : ∀ a b : ℕ, Nat.Coprime a b → g (a * b) = g a * g b)
    (hg_pp : ∀ p e : ℕ, Nat.Prime p → 1 ≤ e →
      0 ≤ g (p ^ e) ∧ g (p ^ e) ≤ 16 * ((51 / 50 : ℝ) ^ e)) :
    (N : ℝ) / Real.log (N : ℝ) ≤ targetBound N g := by
  unfold targetBound
  have hS := one_le_Sfun N
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hexp_ge1 : 1 ≤ Real.exp (∑ p ∈ (Icc 1 N).filter Nat.Prime, g p / (p : ℝ)) :=
    Real.one_le_exp (sum_nonneg fun p hp =>
      div_nonneg (mult_nonneg g hg1 hg_mul hg_pp (mem_filter.mp hp).2.one_lt.le) (by positivity))
  calc
    (N : ℝ) / Real.log (N : ℝ) = 1 * ((N : ℝ) / Real.log (N : ℝ)) * 1 := by ring
    _ ≤ _ := by gcongr

private lemma sum_vonMangoldt_le_of_card {N : ℕ} {g : ℕ → ℝ} {C_pow θ K : ℝ} {k : ℕ}
    {S : Finset ℕ} (hN : 2 ≤ N) (hC : 0 < C_pow) (hK : 0 ≤ K) (hθ : θ < 1 - 4 / 100)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ n < N)
    (hg_nn : ∀ n : ℕ, 1 ≤ n → 0 ≤ g n)
    (hg_pow : ∀ n : ℕ, 1 ≤ n → g n ≤ C_pow * (n : ℝ) ^ (4 / 100 : ℝ))
    (hcard : (S.card : ℝ) ≤ K * (N : ℝ) ^ θ * (Real.log (N : ℝ)) ^ k) :
    ∑ n ∈ S, vonMangoldt (N - n) * g n ≤
      (K * C_pow * (((k + 2 : ℕ) : ℝ) / (1 - 4 / 100 - θ)) ^ (k + 2)) *
        ((N : ℝ) / Real.log (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hterm : ∀ n ∈ S, vonMangoldt (N - n) * g n ≤
      Real.log (N : ℝ) * (C_pow * (N : ℝ) ^ (4 / 100 : ℝ)) := by
    intro n hn
    have ⟨hn1, hnN⟩ := hS n hn
    have hlam : vonMangoldt (N - n) ≤ Real.log (N : ℝ) :=
      vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast (by omega : 0 < N - n))
        (by exact_mod_cast Nat.sub_le N n))
    have hgn : g n ≤ C_pow * (N : ℝ) ^ (4 / 100 : ℝ) :=
      (hg_pow n hn1).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hnN.le) (by norm_num)) hC.le)
    exact mul_le_mul hlam hgn (hg_nn n hn1) hlog_pos.le
  let α : ℝ := 1 - 4 / 100 - θ
  have hα : 0 < α := by dsimp only [α]; linarith
  have hmain := rpow_mul_log_pow_le_div_log (x := (N : ℝ)) (α := α) (k := k + 1) hN1 hα
  have hexp : (N : ℝ) ^ θ * (N : ℝ) ^ (4 / 100 : ℝ) = (N : ℝ) ^ (1 - α) := by
    rw [← Real.rpow_add hN_pos]; congr 1; dsimp only [α]; ring
  calc
    ∑ n ∈ S, vonMangoldt (N - n) * g n
        ≤ (S.card : ℝ) * (Real.log (N : ℝ) * (C_pow * (N : ℝ) ^ (4 / 100 : ℝ))) := by
          rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hterm
    _ ≤ (K * (N : ℝ) ^ θ * (Real.log (N : ℝ)) ^ k) *
          (Real.log (N : ℝ) * (C_pow * (N : ℝ) ^ (4 / 100 : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (K * C_pow) * ((N : ℝ) ^ (1 - α) * (Real.log (N : ℝ)) ^ (k + 1)) := by
          rw [← hexp, pow_succ]; ring
    _ ≤ (K * C_pow) * ((((k + 2 : ℕ) : ℝ) / α) ^ (k + 2) * ((N : ℝ) / Real.log (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = (K * C_pow * (((k + 2 : ℕ) : ℝ) / α) ^ (k + 2)) * ((N : ℝ) / Real.log (N : ℝ)) := by ring

private lemma selberg_inner_bound {N a D : ℕ} {g : ℕ → ℝ} {c Gb : ℝ} {B : Finset ℕ}
    (hN : 2 ≤ N) (hNe : Even N) (ha1 : 1 ≤ a) (hcop : Nat.Coprime a N)
    (hD : 2 ≤ D) (hc : 0 < c) (hGb : 0 ≤ Gb)
    (hlogD : Real.log (N : ℝ) / c ≤ Real.log (D : ℝ))
    (hD4 : (D : ℝ) ^ 4 ≤ (N : ℝ) ^ (1 / 4 : ℝ))
    (hg_mul : ∀ x y : ℕ, Nat.Coprime x y → g (x * y) = g x * g y)
    (hg_nn : ∀ n : ℕ, 1 ≤ n → 0 ≤ g n)
    (hB_sub : B ⊆ (Icc 1 (N / a)).filter (fun q : ℕ =>
      ∀ p ≤ D, Nat.Prime p → ¬ ((p : ℤ) ∣ (q : ℤ) * ((N : ℤ) - (a : ℤ) * (q : ℤ)))))
    (hB_prop : ∀ b ∈ B, 1 ≤ b ∧ a * b < N ∧ Nat.Coprime a b ∧ g b ≤ Gb) :
    ∑ b ∈ B, vonMangoldt (N - a * b) * g (a * b) ≤
      (12 * c ^ 2 * Gb * Sfun N * ((N : ℝ) / Real.log (N : ℝ))) *
        (g a * oddEuler a / (a : ℝ)) +
      (Real.log (N : ℝ) * Gb * (N : ℝ) ^ (1 / 4 : ℝ)) * g a := by
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlogD_pos : 0 < Real.log (D : ℝ) := lt_of_lt_of_le (by positivity) hlogD
  have hga_nn : 0 ≤ g a := hg_nn a ha1
  have hS_pos : 0 < Sfun N := Sfun_pos N
  have hoe_a_pos : 0 < oddEuler a := oddEuler_pos a
  have hterm : ∀ b ∈ B, vonMangoldt (N - a * b) * g (a * b) ≤
      Real.log (N : ℝ) * Gb * g a := by
    intro b hb
    obtain ⟨hb1, habN, hcop_ab, hgb⟩ := hB_prop b hb
    have hlam : vonMangoldt (N - a * b) ≤ Real.log (N : ℝ) :=
      vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast (by omega : 0 < N - a * b))
        (by exact_mod_cast Nat.sub_le N (a * b)))
    rw [hg_mul a b hcop_ab]
    calc
      vonMangoldt (N - a * b) * (g a * g b)
          ≤ Real.log (N : ℝ) * (g a * Gb) :=
            mul_le_mul hlam (mul_le_mul_of_nonneg_left hgb hga_nn)
              (mul_nonneg hga_nn (hg_nn b hb1)) hlog_pos.le
      _ = Real.log (N : ℝ) * Gb * g a := by ring
  have hsieve := selberg_two_form_upper (N := N) (r := a) (X := N / a) (D := D)
    hNe (by omega) (by omega) hcop hD
  have hcard1 := (Nat.cast_le.mpr (card_le_card hB_sub)).trans hsieve
  have hoe_le : oddEuler (N * a) ≤ Sfun N * oddEuler a :=
    (oddEuler_le_mul N a (by omega) (by omega)).trans
      (mul_le_mul_of_nonneg_right (oddEuler_le_Sfun N) hoe_a_pos.le)
  have hinv_log : 1 / (Real.log (D : ℝ)) ^ 2 ≤ c ^ 2 / (Real.log (N : ℝ)) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq := pow_le_pow_left₀ (by positivity) hlogD 2
    rw [div_pow, div_le_iff₀ (by positivity)] at hsq
    nlinarith
  have hmain_c :
      12 * oddEuler (N * a) * ((N / a : ℕ) : ℝ) / (Real.log (D : ℝ)) ^ 2 ≤
      12 * c ^ 2 * Sfun N * oddEuler a * ((N : ℝ) / (a : ℝ)) / (Real.log (N : ℝ)) ^ 2 := by
    have h1 : 12 * oddEuler (N * a) * ((N / a : ℕ) : ℝ) ≤
        12 * (Sfun N * oddEuler a) * ((N : ℝ) / (a : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hoe_le (by norm_num)) Nat.cast_div_le
        (by positivity) (by positivity)
    calc
      12 * oddEuler (N * a) * ((N / a : ℕ) : ℝ) / (Real.log (D : ℝ)) ^ 2
          = (12 * oddEuler (N * a) * ((N / a : ℕ) : ℝ)) * (1 / (Real.log (D : ℝ)) ^ 2) := by ring
      _ ≤ (12 * (Sfun N * oddEuler a) * ((N : ℝ) / (a : ℝ))) *
            (c ^ 2 / (Real.log (N : ℝ)) ^ 2) :=
          mul_le_mul h1 hinv_log (by positivity) (by positivity)
      _ = 12 * c ^ 2 * Sfun N * oddEuler a * ((N : ℝ) / (a : ℝ)) / (Real.log (N : ℝ)) ^ 2 := by ring
  have hcard2 : (B.card : ℝ) ≤
      12 * c ^ 2 * Sfun N * oddEuler a * ((N : ℝ) / (a : ℝ)) / (Real.log (N : ℝ)) ^ 2 +
      (N : ℝ) ^ (1 / 4 : ℝ) := by linarith
  calc
    ∑ b ∈ B, vonMangoldt (N - a * b) * g (a * b)
        ≤ (B.card : ℝ) * (Real.log (N : ℝ) * Gb * g a) := by
          rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hterm
    _ ≤ (12 * c ^ 2 * Sfun N * oddEuler a * ((N : ℝ) / (a : ℝ)) / (Real.log (N : ℝ)) ^ 2 +
          (N : ℝ) ^ (1 / 4 : ℝ)) * (Real.log (N : ℝ) * Gb * g a) :=
          mul_le_mul_of_nonneg_right hcard2 (by positivity)
    _ = (12 * c ^ 2 * Gb * Sfun N * ((N : ℝ) / Real.log (N : ℝ))) *
          (g a * oddEuler a / (a : ℝ)) +
        (Real.log (N : ℝ) * Gb * (N : ℝ) ^ (1 / 4 : ℝ)) * g a := by
          field_simp [hlog_pos.ne', (show (a : ℝ) ≠ 0 by exact_mod_cast (by omega : a ≠ 0))]

private lemma sum_g_le_of_sub_Icc_rpow {N : ℕ} {g : ℕ → ℝ} {C_pow : ℝ} {A : Finset ℕ}
    (hN : 2 ≤ N) (hC : 0 < C_pow)
    (hg_pow : ∀ n : ℕ, 1 ≤ n → g n ≤ C_pow * (n : ℝ) ^ (4 / 100 : ℝ))
    (hA : A ⊆ Icc 1 ⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊) :
    ∑ a ∈ A, g a ≤ C_pow * (N : ℝ) ^ (29 / 100 : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hA_card : (A.card : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have hc : A.card ≤ ⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊ :=
      (card_le_card hA).trans (by simp [Nat.card_Icc])
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))
  have hga : ∀ a ∈ A, g a ≤ C_pow * (N : ℝ) ^ (4 / 100 : ℝ) := fun a ha => by
    have hi := mem_Icc.mp (hA ha)
    have ha_leN : (a : ℝ) ≤ (N : ℝ) :=
      ((Nat.cast_le.mpr hi.2).trans (Nat.floor_le (by positivity))).trans <| by
        calc
          (N : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num)
          _ = (N : ℝ) := Real.rpow_one _
    exact (hg_pow a hi.1).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ha_leN (by norm_num)) hC.le)
  calc
    ∑ a ∈ A, g a ≤ (A.card : ℝ) * (C_pow * (N : ℝ) ^ (4 / 100 : ℝ)) := by
      rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hga
    _ ≤ (N : ℝ) ^ (1 / 4 : ℝ) * (C_pow * (N : ℝ) ^ (4 / 100 : ℝ)) :=
      mul_le_mul_of_nonneg_right hA_card (by positivity)
    _ = C_pow * ((N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (4 / 100 : ℝ)) := by ring
    _ = C_pow * (N : ℝ) ^ (29 / 100 : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num

private noncomputable def smoothConst : ℝ :=
  ∏ p ∈ (Icc 1 ⌊Real.exp 240⌋₊).filter Nat.Prime, (1 - (p : ℝ) ^ (-1 / 4 : ℝ))⁻¹

private lemma smoothConst_pos : 0 < smoothConst := by
  unfold smoothConst
  refine prod_pos fun p hp => ?_
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.two_le
  have hlt1 : (p : ℝ) ^ (-1 / 4 : ℝ) < 1 := by
    rw [show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by ring, Real.rpow_neg (by linarith)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) (by norm_num))
  exact inv_pos.mpr (by linarith)

/-! ## Section 6: Bounds for Pieces 0a, 0b, 1, 2, 3, 4, 5 -/

private lemma card_piece0a_supp_le {N : ℕ} :
    ((((Ico 2 N).filter (fun n : ℕ => Nat.Coprime n N)).filter
        (fun n : ℕ => ¬ Nat.Prime (N - n))).filter (fun n : ℕ => IsPrimePow (N - n))).card ≤
      Nat.sqrt N * ⌊2 * Real.log (N : ℝ)⌋₊ := by
  let S := (((Ico 2 N).filter (fun n : ℕ => Nat.Coprime n N)).filter
    (fun n : ℕ => ¬ Nat.Prime (N - n))).filter (fun n : ℕ => IsPrimePow (N - n))
  let E := ⌊2 * Real.log (N : ℝ)⌋₊
  have hsub : S ⊆ ((Icc 2 (Nat.sqrt N)) ×ˢ (Icc 2 E)).image (fun pe => N - pe.1 ^ pe.2) := by
    intro n hn
    have h1 := mem_filter.mp hn
    have h2 := mem_filter.mp h1.1
    have hn_ico := mem_Ico.mp (mem_filter.mp h2.1).1
    obtain ⟨p, e, hp_p, he_pos, hpe_eq⟩ := (isPrimePow_def (N - n)).mp h1.2
    have hp_pr : Nat.Prime p := Nat.prime_iff.mpr hp_p
    have he2 : 2 ≤ e := by
      by_contra hlt; have he1 : e = 1 := by omega
      rw [he1, pow_one] at hpe_eq; exact h2.2 (hpe_eq ▸ hp_pr)
    have hp_le : p ≤ Nat.sqrt N := Nat.le_sqrt.mpr <| by
      rw [show p * p = p ^ 2 by ring]
      exact (Nat.pow_le_pow_right hp_pr.pos he2).trans (hpe_eq.le.trans (Nat.sub_le N n))
    have he_le : e ≤ E := by
      have h2e : 2 ^ e ≤ N :=
        (Nat.pow_le_pow_left hp_pr.two_le e).trans (hpe_eq.le.trans (Nat.sub_le N n))
      have hlog := Real.log_le_log (by positivity) (show ((2 ^ e : ℕ) : ℝ) ≤ (N : ℝ) by
        exact_mod_cast h2e)
      rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at hlog
      have hhalf := half_le_log_two
      have he_nn : (0 : ℝ) ≤ (e : ℝ) := by positivity
      exact Nat.le_floor (by nlinarith)
    refine mem_image.mpr ⟨(p, e), mem_product.mpr
      ⟨mem_Icc.mpr ⟨hp_pr.two_le, hp_le⟩, mem_Icc.mpr ⟨he2, he_le⟩⟩, ?_⟩
    dsimp only; rw [hpe_eq]; omega
  calc
    S.card ≤ (((Icc 2 (Nat.sqrt N)) ×ˢ (Icc 2 E)).image (fun pe => N - pe.1 ^ pe.2)).card :=
      card_le_card hsub
    _ ≤ (Icc 2 (Nat.sqrt N)).card * (Icc 2 E).card :=
      card_image_le.trans (card_product _ _).le
    _ ≤ Nat.sqrt N * E := by
      rw [Nat.card_Icc, Nat.card_Icc]; exact Nat.mul_le_mul (by omega) (by omega)

private lemma piece2_bound {N : ℕ} {g : ℕ → ℝ} {C_pow : ℝ}
    (hN : 2 ≤ N) (hNe : Even N) (hlogN : 5000 ≤ Real.log (N : ℝ)) (hCpow : 0 < C_pow)
    (hg1 : g 1 = 1) (hg_mul : ∀ a b : ℕ, Nat.Coprime a b → g (a * b) = g a * g b)
    (hg_pp : ∀ p e : ℕ, Nat.Prime p → 1 ≤ e →
      0 ≤ g (p ^ e) ∧ g (p ^ e) ≤ 16 * ((51 / 50 : ℝ) ^ e))
    (hg_pow : ∀ n : ℕ, 1 ≤ n → g n ≤ C_pow * (n : ℝ) ^ (4 / 100 : ℝ)) :
    let D0 := ⌊(N : ℝ) ^ (1 / 16 : ℝ)⌋₊
    let A2 := (Icc 1 ⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊).filter (fun a : ℕ => Nat.Coprime a N)
    let B2 : ℕ → Finset ℕ := fun a =>
      (Icc 1 (N / a)).filter (fun b : ℕ =>
        a * b < N ∧ Nat.Coprime a b ∧
        (∀ q ∈ b.primeFactors, (N : ℝ) ^ (1 / 16 : ℝ) < (q : ℝ)) ∧
        (∀ p ≤ D0, Nat.Prime p → ¬ ((p : ℤ) ∣ (b : ℤ) * ((N : ℤ) - (a : ℤ) * (b : ℤ)))))
    ∑ a ∈ A2, ∑ b ∈ B2 a, vonMangoldt (N - a * b) * g (a * b) ≤
      ((17 : ℝ) ^ 16 * 12 * 1024 * Real.exp 1000 +
        (17 : ℝ) ^ 16 * C_pow * (2 / (46 / 100 : ℝ)) ^ 2) * targetBound N g := by
  classical
  intro D0 A2 B2
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hg_nn : ∀ n : ℕ, 1 ≤ n → 0 ≤ g n := fun _ hn => mult_nonneg g hg1 hg_mul hg_pp hn
  have hN32 : 2 ≤ (N : ℝ) ^ ((1 / 16 : ℝ) / 2) := by
    rw [Real.rpow_def_of_pos hN_pos]
    linarith [Real.add_one_le_exp (Real.log (N : ℝ) * ((1 / 16 : ℝ) / 2))]
  have hD0_info := floor_rpow_ge_and_log hN hN32
  have hD0_4 : (D0 : ℝ) ^ 4 ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    calc
      (D0 : ℝ) ^ 4 ≤ ((N : ℝ) ^ (1 / 16 : ℝ)) ^ (4 : ℕ) :=
        pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity)) 4
      _ = (N : ℝ) ^ (1 / 4 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; norm_num
  have hinner : ∀ a ∈ A2,
      ∑ b ∈ B2 a, vonMangoldt (N - a * b) * g (a * b) ≤
        ((17 : ℝ) ^ 16 * 12 * 1024 * Sfun N * ((N : ℝ) / Real.log (N : ℝ))) *
          (g a * oddEuler a * (a : ℝ) ^ ((0 : ℝ) - 1)) +
        ((17 : ℝ) ^ 16 * Real.log (N : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) * g a := by
    intro a ha
    have ha_f := mem_filter.mp ha
    have ha1 : 1 ≤ a := (mem_Icc.mp ha_f.1).1
    have hs := selberg_inner_bound (B := B2 a) hN hNe ha1 ha_f.2 hD0_info.1
      (c := 32) (Gb := (17 : ℝ) ^ 16)
      (by norm_num) (by positivity) (by linarith [hD0_info.2]) hD0_4 hg_mul hg_nn
      (fun b hb => by
        dsimp only [B2] at hb
        exact mem_filter.mpr ⟨(mem_filter.mp hb).1, (mem_filter.mp hb).2.2.2.2⟩)
      (fun b hb => by
        dsimp only [B2] at hb
        have hbf := mem_filter.mp hb
        have hb1 := (mem_Icc.mp hbf.1).1
        have hbN : b < N := lt_of_le_of_lt (Nat.le_mul_of_pos_left b (by omega)) hbf.2.1
        have hgb : g b ≤ (17 : ℝ) ^ 16 :=
          (mult_le_seventeen_pow_of_min_prime g hg1 hg_mul hg_pp hN hb1 hbN
            (k := 16) (by norm_num) (by simpa using hbf.2.2.2.1)).trans
            (pow_le_pow_right₀ (by norm_num) (by omega))
        exact ⟨hb1, hbf.2.1, hbf.2.2.1, hgb⟩)
    have ha_inv : (a : ℝ) ^ ((0 : ℝ) - 1) = 1 / (a : ℝ) := by
      rw [zero_sub, Real.rpow_neg_one, one_div]
    rw [ha_inv]
    convert hs using 1; ring
  have hsum_split :
      ∑ a ∈ A2, ∑ b ∈ B2 a, vonMangoldt (N - a * b) * g (a * b) ≤
        ((17 : ℝ) ^ 16 * 12 * 1024 * Sfun N * ((N : ℝ) / Real.log (N : ℝ))) *
          (∑ a ∈ A2, g a * oddEuler a * (a : ℝ) ^ ((0 : ℝ) - 1)) +
        ((17 : ℝ) ^ 16 * Real.log (N : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) * ∑ a ∈ A2, g a := by
    calc
      ∑ a ∈ A2, ∑ b ∈ B2 a, vonMangoldt (N - a * b) * g (a * b)
          ≤ ∑ a ∈ A2, _ := sum_le_sum hinner
      _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have heuler_A2 :
      ∑ a ∈ A2, g a * oddEuler a * (a : ℝ) ^ ((0 : ℝ) - 1) ≤
        Real.exp 1000 * Real.exp (∑ p ∈ (Icc 1 N).filter Nat.Prime, g p / (p : ℝ)) := by
    have h := sum_mult_oddEuler_div_le g hg1 hg_mul hg_pp (Y := (N : ℝ)) (δ := 0) (M_δ := 0)
      hN1.le le_rfl (by norm_num) (by simp) A2
      (fun a ha => (mem_Icc.mp (mem_filter.mp ha).1).1)
      (fun a ha p hp => by
        have ha_icc := mem_Icc.mp (mem_filter.mp ha).1
        have ha_leN : (a : ℝ) ≤ (N : ℝ) :=
          ((Nat.cast_le.mpr ha_icc.2).trans (Nat.floor_le (by positivity))).trans
            ((Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans
              (Real.rpow_one _).le)
        exact (Nat.cast_le.mpr (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp))).trans
          ha_leN)
    rw [Nat.floor_natCast] at h
    simpa [Real.exp_add, mul_comm] using h
  have hmain_part :
      ((17 : ℝ) ^ 16 * 12 * 1024 * Sfun N * ((N : ℝ) / Real.log (N : ℝ))) *
        (∑ a ∈ A2, g a * oddEuler a * (a : ℝ) ^ ((0 : ℝ) - 1)) ≤
      ((17 : ℝ) ^ 16 * 12 * 1024 * Real.exp 1000) * targetBound N g := by
    have hS := Sfun_pos N
    have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
    calc
      _ ≤ ((17 : ℝ) ^ 16 * 12 * 1024 * Sfun N * ((N : ℝ) / Real.log (N : ℝ))) *
            (Real.exp 1000 * Real.exp (∑ p ∈ (Icc 1 N).filter Nat.Prime, g p / (p : ℝ))) :=
          mul_le_mul_of_nonneg_left heuler_A2 (by positivity)
      _ = ((17 : ℝ) ^ 16 * 12 * 1024 * Real.exp 1000) * targetBound N g := by
          unfold targetBound; ring
  have herr_part :
      ((17 : ℝ) ^ 16 * Real.log (N : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) * ∑ a ∈ A2, g a ≤
        ((17 : ℝ) ^ 16 * C_pow * (2 / (46 / 100 : ℝ)) ^ 2) * targetBound N g := by
    have hsum_ga := sum_g_le_of_sub_Icc_rpow (A := A2) hN hCpow hg_pow (filter_subset _ _)
    have hlog_b := rpow_mul_log_pow_le_div_log (x := (N : ℝ)) (α := 46 / 100) (k := 1) hN1 (by norm_num)
    have hcomb : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (29 / 100 : ℝ) =
        (N : ℝ) ^ (1 - (46 / 100 : ℝ)) := by rw [← Real.rpow_add hN_pos]; norm_num
    have htarget := div_log_le_targetBound hN hg1 hg_mul hg_pp
    have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
    calc
      ((17 : ℝ) ^ 16 * Real.log (N : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) * ∑ a ∈ A2, g a
          ≤ ((17 : ℝ) ^ 16 * Real.log (N : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) *
              (C_pow * (N : ℝ) ^ (29 / 100 : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_ga (by positivity)
      _ = ((17 : ℝ) ^ 16 * C_pow) * ((N : ℝ) ^ (1 - (46 / 100 : ℝ)) * (Real.log (N : ℝ)) ^ 1) := by
            rw [← hcomb]; ring
      _ ≤ ((17 : ℝ) ^ 16 * C_pow) *
            (((2 : ℝ) / (46 / 100 : ℝ)) ^ 2 * ((N : ℝ) / Real.log (N : ℝ))) :=
            mul_le_mul_of_nonneg_left (by simpa using hlog_b) (by positivity)
      _ = ((17 : ℝ) ^ 16 * C_pow * (2 / (46 / 100 : ℝ)) ^ 2) * ((N : ℝ) / Real.log (N : ℝ)) := by
            ring
      _ ≤ ((17 : ℝ) ^ 16 * C_pow * (2 / (46 / 100 : ℝ)) ^ 2) * targetBound N g :=
            mul_le_mul_of_nonneg_left htarget (by positivity)
  linarith

open Classical in
private lemma card_piece3_le {N : ℕ} (hN : 2 ≤ N) :
    (((Ico 2 N).filter (fun n : ℕ =>
      ∃ p e : ℕ, Nat.Prime p ∧ (p : ℝ) ≤ (N : ℝ) ^ (1 / 16 : ℝ) ∧
        p ^ e ∣ n ∧ (N : ℝ) ^ (1 / 8 : ℝ) < ((p ^ e : ℕ) : ℝ))).card : ℝ) ≤
      (N : ℝ) ^ (15 / 16 : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let S3 := (Ico 2 N).filter (fun n : ℕ =>
    ∃ p e : ℕ, Nat.Prime p ∧ (p : ℝ) ≤ (N : ℝ) ^ (1 / 16 : ℝ) ∧
      p ^ e ∣ n ∧ (N : ℝ) ^ (1 / 8 : ℝ) < ((p ^ e : ℕ) : ℝ))
  let P3 := (Icc 2 ⌊(N : ℝ) ^ (1 / 16 : ℝ)⌋₊).filter Nat.Prime
  let e0 : ℕ → ℕ := fun p => ⌊Real.log ((N : ℝ) ^ (1 / 8 : ℝ)) / Real.log (p : ℝ)⌋₊ + 1
  have he0_gt : ∀ p ∈ P3, (N : ℝ) ^ (1 / 8 : ℝ) < ((p ^ e0 p : ℕ) : ℝ) := by
    intro p hp
    have hp_pr := (mem_filter.mp hp).2
    have hlogp := Real.log_pos (by exact_mod_cast hp_pr.one_lt : (1 : ℝ) < (p : ℝ))
    have hlt : Real.log ((N : ℝ) ^ (1 / 8 : ℝ)) / Real.log (p : ℝ) < (e0 p : ℝ) := by
      dsimp only [e0]; push_cast; exact Nat.lt_floor_add_one _
    have hmul := (div_lt_iff₀ hlogp).mp hlt
    rw [← Real.log_pow, ← Nat.cast_pow] at hmul
    exact (Real.log_lt_log_iff (by positivity) (by exact_mod_cast pow_pos hp_pr.pos _)).mp hmul
  have hsub : S3 ⊆ P3.biUnion (fun p => (Icc 1 (N / p ^ e0 p)).image (fun k => p ^ e0 p * k)) := by
    intro n hn
    have hf := mem_filter.mp hn
    have hn_ico := mem_Ico.mp hf.1
    obtain ⟨p, e, hp_pr, hp_le, hpe_dvd, hpe_gt⟩ := hf.2
    have hpP3 : p ∈ P3 := mem_filter.mpr ⟨mem_Icc.mpr ⟨hp_pr.two_le, Nat.le_floor hp_le⟩, hp_pr⟩
    have hlogp := Real.log_pos (by exact_mod_cast hp_pr.one_lt : (1 : ℝ) < (p : ℝ))
    have he0_le : e0 p ≤ e := by
      have hlog := Real.log_lt_log (by positivity) hpe_gt
      rw [Nat.cast_pow, Real.log_pow] at hlog
      have hdiv_nn : 0 ≤ Real.log ((N : ℝ) ^ (1 / 8 : ℝ)) / Real.log (p : ℝ) :=
        div_nonneg (Real.log_nonneg (Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N))
          (by norm_num))) hlogp.le
      have hfl := (Nat.floor_lt hdiv_nn).mpr ((div_lt_iff₀ hlogp).mpr hlog)
      dsimp only [e0]; omega
    obtain ⟨k, hk⟩ := dvd_trans (Nat.pow_dvd_pow p he0_le) hpe_dvd
    have hpe0_pos : 0 < p ^ e0 p := pow_pos hp_pr.pos _
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hk; omega
    have hk_le : k ≤ N / p ^ e0 p :=
      (Nat.le_div_iff_mul_le hpe0_pos).mpr (by rw [mul_comm, ← hk]; exact hn_ico.2.le)
    exact mem_biUnion.mpr ⟨p, hpP3, mem_image.mpr ⟨k, mem_Icc.mpr ⟨hk1, hk_le⟩, hk.symm⟩⟩
  have hc1 : S3.card ≤ ∑ p ∈ P3, (N / p ^ e0 p) :=
    (card_le_card hsub).trans (card_biUnion_le.trans
      (sum_le_sum fun _ _ => card_image_le.trans (by simp [Nat.card_Icc])))
  have hP3_card : (P3.card : ℝ) ≤ (N : ℝ) ^ (1 / 16 : ℝ) := by
    have hc : P3.card ≤ ⌊(N : ℝ) ^ (1 / 16 : ℝ)⌋₊ :=
      (card_le_card (filter_subset _ _)).trans (by rw [Nat.card_Icc]; omega)
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))
  calc
    (S3.card : ℝ) ≤ ∑ p ∈ P3, ((N / p ^ e0 p : ℕ) : ℝ) := by
      rw [← Nat.cast_sum]; exact_mod_cast hc1
    _ ≤ ∑ _p ∈ P3, (N : ℝ) ^ (7 / 8 : ℝ) := sum_le_sum fun p hp => by
      calc
        ((N / p ^ e0 p : ℕ) : ℝ) ≤ (N : ℝ) / ((p ^ e0 p : ℕ) : ℝ) := Nat.cast_div_le
        _ ≤ (N : ℝ) / (N : ℝ) ^ (1 / 8 : ℝ) :=
          div_le_div_of_nonneg_left hN_pos.le (by positivity) (he0_gt p hp).le
        _ = (N : ℝ) ^ (7 / 8 : ℝ) := by
          rw [show (N : ℝ) / (N : ℝ) ^ (1 / 8 : ℝ) = (N : ℝ) ^ (1 : ℝ) / (N : ℝ) ^ (1 / 8 : ℝ) by
            rw [Real.rpow_one], ← Real.rpow_sub hN_pos]
          norm_num
    _ = (P3.card : ℝ) * (N : ℝ) ^ (7 / 8 : ℝ) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) ^ (1 / 16 : ℝ) * (N : ℝ) ^ (7 / 8 : ℝ) :=
      mul_le_mul_of_nonneg_right hP3_card (by positivity)
    _ = (N : ℝ) ^ (15 / 16 : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num

open Classical in
private lemma card_piece4_le {N : ℕ} (hN : 2 ≤ N) :
    let P240 := (Icc 1 ⌊Real.exp 240⌋₊).filter Nat.Prime
    (((Ico 2 N).filter (fun n : ℕ =>
      ∃ a b : ℕ, n = a * b ∧ 1 ≤ a ∧ 1 ≤ b ∧
        (N : ℝ) ^ (1 / 8 : ℝ) < (a : ℝ) ∧ a.primeFactors ⊆ P240)).card : ℝ) ≤
      smoothConst * (N : ℝ) ^ (29 / 32 : ℝ) := by
  intro P240
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let S4 := (Ico 2 N).filter (fun n : ℕ =>
    ∃ a b : ℕ, n = a * b ∧ 1 ≤ a ∧ 1 ≤ b ∧
      (N : ℝ) ^ (1 / 8 : ℝ) < (a : ℝ) ∧ a.primeFactors ⊆ P240)
  let A4 := (Icc 1 N).filter (fun a : ℕ => (N : ℝ) ^ (1 / 8 : ℝ) < (a : ℝ) ∧ a.primeFactors ⊆ P240)
  have hsub : S4 ⊆ A4.biUnion (fun a => (Icc 1 (N / a)).image (fun b => a * b)) := by
    intro n hn
    have hf := mem_filter.mp hn
    have hn_ico := mem_Ico.mp hf.1
    obtain ⟨a, b, rfl, ha1, hb1, ha_gt, ha_pf⟩ := hf.2
    have ha_leN : a ≤ N := (Nat.le_mul_of_pos_right a (by omega : 0 < b)).trans hn_ico.2.le
    have hb_le : b ≤ N / a :=
      (Nat.le_div_iff_mul_le (by omega : 0 < a)).mpr (by rw [mul_comm]; exact hn_ico.2.le)
    exact mem_biUnion.mpr ⟨a, mem_filter.mpr ⟨mem_Icc.mpr ⟨ha1, ha_leN⟩, ha_gt, ha_pf⟩,
      mem_image.mpr ⟨b, mem_Icc.mpr ⟨hb1, hb_le⟩, rfl⟩⟩
  have hprod_le : ∑ a ∈ A4, (a : ℝ) ^ (-1 / 4 : ℝ) ≤ smoothConst := by
    have h1 := sum_mult_le_prod_primes P240 (fun _ hp => (mem_filter.mp hp).2) N
      (fun a => (a : ℝ) ^ (-1 / 4 : ℝ)) (by simp)
      (fun _ _ _ _ _ => by rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)])
      (fun _ _ => by positivity) A4
      (fun _ ha => (mem_Icc.mp (mem_filter.mp ha).1).1)
      (fun _ ha => (mem_filter.mp ha).2.2)
      (fun _ ha _ _ => (factorization_le_self (mem_Icc.mp (mem_filter.mp ha).1).1).trans
        (mem_Icc.mp (mem_filter.mp ha).1).2)
    refine h1.trans ?_
    unfold smoothConst
    refine prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => by positivity) fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.two_le
    have hlt1 : (p : ℝ) ^ (-1 / 4 : ℝ) < 1 := by
      rw [show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by ring, Real.rpow_neg (by linarith)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) (by norm_num))
    have heq : ∑ e ∈ range (N + 1), ((p ^ e : ℕ) : ℝ) ^ (-1 / 4 : ℝ) =
        ∑ e ∈ range (N + 1), ((p : ℝ) ^ (-1 / 4 : ℝ)) ^ e :=
      sum_congr rfl fun e _ => by
        rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
          mul_comm, Real.rpow_mul (by linarith), Real.rpow_natCast]
    rw [heq]; exact geom_sum_le_inv (by positivity) hlt1 (N + 1)
  have hsum_inv : ∑ a ∈ A4, (1 : ℝ) / (a : ℝ) ≤ (N : ℝ) ^ (-3 / 32 : ℝ) * smoothConst := by
    have hrankin : ∑ a ∈ A4, (1 : ℝ) / (a : ℝ) ≤
        (N : ℝ) ^ (-3 / 32 : ℝ) * ∑ a ∈ A4, (a : ℝ) ^ (-1 / 4 : ℝ) := by
      rw [mul_sum]
      refine sum_le_sum fun a ha => ?_
      have ha_f := mem_filter.mp ha
      have ha_pos : (0 : ℝ) < (a : ℝ) := by
        exact_mod_cast (by have := (mem_Icc.mp ha_f.1).1; omega : 0 < a)
      have hpow : (a : ℝ) ^ (-3 / 4 : ℝ) ≤ (N : ℝ) ^ (-3 / 32 : ℝ) :=
        (Real.rpow_le_rpow_of_nonpos (by positivity) ha_f.2.1.le (by norm_num)).trans
          (by rw [← Real.rpow_mul hN_pos.le]; norm_num)
      calc
        (1 : ℝ) / (a : ℝ) = (a : ℝ) ^ (-3 / 4 : ℝ) * (a : ℝ) ^ (-1 / 4 : ℝ) := by
          rw [← Real.rpow_add ha_pos, show (-3 / 4 : ℝ) + (-1 / 4 : ℝ) = -1 by norm_num,
            Real.rpow_neg_one, one_div]
        _ ≤ (N : ℝ) ^ (-3 / 32 : ℝ) * (a : ℝ) ^ (-1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
    exact hrankin.trans (mul_le_mul_of_nonneg_left hprod_le (by positivity))
  have hc1 : S4.card ≤ ∑ a ∈ A4, (N / a) :=
    (card_le_card hsub).trans (card_biUnion_le.trans
      (sum_le_sum fun _ _ => card_image_le.trans (by simp [Nat.card_Icc])))
  calc
    (S4.card : ℝ) ≤ ∑ a ∈ A4, ((N / a : ℕ) : ℝ) := by rw [← Nat.cast_sum]; exact_mod_cast hc1
    _ ≤ (N : ℝ) * ∑ a ∈ A4, (1 : ℝ) / (a : ℝ) := by
      rw [mul_sum]
      exact sum_le_sum fun a _ =>
        Nat.cast_div_le.trans (by rw [div_eq_mul_one_div])
    _ ≤ (N : ℝ) * ((N : ℝ) ^ (-3 / 32 : ℝ) * smoothConst) :=
      mul_le_mul_of_nonneg_left hsum_inv hN_pos.le
    _ = smoothConst * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-3 / 32 : ℝ)) := by
      rw [Real.rpow_one]; ring
    _ = smoothConst * (N : ℝ) ^ (29 / 32 : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num

private lemma piece5_bound {N : ℕ} {g : ℕ → ℝ} {C_pow : ℝ}
    (hN : 2 ≤ N) (hNe : Even N) (hlogN : 5000 ≤ Real.log (N : ℝ)) (hCpow : 0 < C_pow)
    (hg1 : g 1 = 1) (hg_mul : ∀ a b : ℕ, Nat.Coprime a b → g (a * b) = g a * g b)
    (hg_pp : ∀ p e : ℕ, Nat.Prime p → 1 ≤ e →
      0 ≤ g (p ^ e) ∧ g (p ^ e) ≤ 16 * ((51 / 50 : ℝ) ^ e))
    (hg_pow : ∀ n : ℕ, 1 ≤ n → g n ≤ C_pow * (n : ℝ) ^ (4 / 100 : ℝ)) :
    let M := ⌊Real.log (N : ℝ) / 240⌋₊
    let A5 : ℕ → Finset ℕ := fun m =>
      (Icc 1 ⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊).filter (fun a : ℕ =>
        Nat.Coprime a N ∧ (N : ℝ) ^ (1 / 8 : ℝ) < (a : ℝ) ∧
        ∀ p ∈ a.primeFactors, (p : ℝ) ≤ (N : ℝ) ^ (1 / (m : ℝ)))
    let B5 : ℕ → ℕ → Finset ℕ := fun m a =>
      (Icc 1 (N / a)).filter (fun b : ℕ =>
        a * b < N ∧ Nat.Coprime a b ∧
        (∀ q ∈ b.primeFactors, (N : ℝ) ^ (1 / ((m + 1 : ℕ) : ℝ)) < (q : ℝ)) ∧
        (∀ p ≤ ⌊(N : ℝ) ^ (1 / ((m + 1 : ℕ) : ℝ))⌋₊, Nat.Prime p →
          ¬ ((p : ℤ) ∣ (b : ℤ) * ((N : ℤ) - (a : ℤ) * (b : ℤ)))))
    ∑ m ∈ Icc 16 M, ∑ a ∈ A5 m, ∑ b ∈ B5 m a, vonMangoldt (N - a * b) * g (a * b) ≤
      (48 * 24624 * Real.exp (34 * Real.exp 24 * 24 + 1000) +
        C_pow * (3 / (179 / 400 : ℝ)) ^ 3) * targetBound N g := by
  classical
  intro M A5 B5
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have h19_exp := nineteen_lt_exp_three
  have hM_bound : (M : ℝ) ≤ Real.log (N : ℝ) / 240 := Nat.floor_le (by positivity)
  have hg_nn : ∀ n : ℕ, 1 ≤ n → 0 ≤ g n := fun _ hn => mult_nonneg g hg1 hg_mul hg_pp hn
  have hper_m : ∀ m ∈ Icc 16 M,
      ∑ a ∈ A5 m, ∑ b ∈ B5 m a, vonMangoldt (N - a * b) * g (a * b) ≤
        (48 * Real.exp (34 * Real.exp 24 * 24 + 1000) * targetBound N g) *
          (((m + 1 : ℕ) : ℝ) ^ 2 * (17 / 19 : ℝ) ^ m) +
        C_pow * (N : ℝ) ^ (221 / 400 : ℝ) * Real.log (N : ℝ) := by
    intro m hm
    have hm16 : 16 ≤ m := (mem_Icc.mp hm).1
    have hmR_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm1R_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hm_le : (m : ℝ) ≤ Real.log (N : ℝ) / 240 :=
      (Nat.cast_le.mpr (mem_Icc.mp hm).2).trans hM_bound
    have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ Real.log (N : ℝ) / 120 := by
      have : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm16
      push_cast; linarith
    let Dm := ⌊(N : ℝ) ^ (1 / ((m + 1 : ℕ) : ℝ))⌋₊
    let Ym := (N : ℝ) ^ (1 / (m : ℝ))
    have hhalf_ge : 2 ≤ (N : ℝ) ^ ((1 / ((m + 1 : ℕ) : ℝ)) / 2) := by
      rw [Real.rpow_def_of_pos hN_pos]
      have h60 : (60 : ℝ) ≤ Real.log (N : ℝ) * ((1 / ((m + 1 : ℕ) : ℝ)) / 2) := by
        rw [show Real.log (N : ℝ) * ((1 / ((m + 1 : ℕ) : ℝ)) / 2) =
          Real.log (N : ℝ) / (2 * ((m + 1 : ℕ) : ℝ)) by ring, le_div_iff₀ (by positivity)]
        linarith
      linarith [Real.add_one_le_exp (Real.log (N : ℝ) * ((1 / ((m + 1 : ℕ) : ℝ)) / 2))]
    have hDm_info := floor_rpow_ge_and_log hN hhalf_ge
    have hDm4 : (Dm : ℝ) ^ 4 ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
      have h4_le : 4 / ((m + 1 : ℕ) : ℝ) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ hm1R_pos (by norm_num)]
        have : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm16
        push_cast; linarith
      calc
        (Dm : ℝ) ^ 4 ≤ ((N : ℝ) ^ (1 / ((m + 1 : ℕ) : ℝ))) ^ (4 : ℕ) :=
          pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity)) 4
        _ = (N : ℝ) ^ (4 / ((m + 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; congr 1; ring
        _ ≤ (N : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1.le h4_le
    have hinner_a : ∀ a ∈ A5 m,
        ∑ b ∈ B5 m a, vonMangoldt (N - a * b) * g (a * b) ≤
          (48 * Sfun N * ((N : ℝ) / Real.log (N : ℝ)) * (((m + 1 : ℕ) : ℝ) ^ 2 * (17 : ℝ) ^ m)) *
            (g a * oddEuler a / (a : ℝ)) +
          (Real.log (N : ℝ) * (17 : ℝ) ^ m * (N : ℝ) ^ (1 / 4 : ℝ)) * g a := by
      intro a ha
      have ha_f := mem_filter.mp ha
      have ha1 : 1 ≤ a := (mem_Icc.mp ha_f.1).1
      have hs := selberg_inner_bound (B := B5 m a) hN hNe ha1 ha_f.2.1 hDm_info.1
        (c := 2 * ((m + 1 : ℕ) : ℝ)) (Gb := (17 : ℝ) ^ m)
        (by positivity) (by positivity)
        (by have := hDm_info.2; convert this using 1; ring) hDm4 hg_mul hg_nn
        (fun b hb => by
          dsimp only [B5] at hb
          exact mem_filter.mpr ⟨(mem_filter.mp hb).1, (mem_filter.mp hb).2.2.2.2⟩)
        (fun b hb => by
          dsimp only [B5] at hb
          have hbf := mem_filter.mp hb
          have hb1 := (mem_Icc.mp hbf.1).1
          have hbN : b < N := lt_of_le_of_lt (Nat.le_mul_of_pos_left b (by omega)) hbf.2.1
          have hgb : g b ≤ (17 : ℝ) ^ m := by
            simpa using mult_le_seventeen_pow_of_min_prime g hg1 hg_mul hg_pp hN hb1 hbN
              (k := m + 1) (by omega) hbf.2.2.2.1
          exact ⟨hb1, hbf.2.1, hbf.2.2.1, hgb⟩)
      convert hs using 1; ring
    have hsplit_a :
        ∑ a ∈ A5 m, ∑ b ∈ B5 m a, vonMangoldt (N - a * b) * g (a * b) ≤
          (48 * Sfun N * ((N : ℝ) / Real.log (N : ℝ)) * (((m + 1 : ℕ) : ℝ) ^ 2 * (17 : ℝ) ^ m)) *
            (∑ a ∈ A5 m, g a * oddEuler a / (a : ℝ)) +
          (Real.log (N : ℝ) * (17 : ℝ) ^ m * (N : ℝ) ^ (1 / 4 : ℝ)) * ∑ a ∈ A5 m, g a := by
      calc
        _ ≤ ∑ a ∈ A5 m, _ := sum_le_sum hinner_a
        _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    let δm : ℝ := 24 * (m : ℝ) / Real.log (N : ℝ)
    have hδ0 : 0 ≤ δm := by positivity
    have hδ1 : δm ≤ 1 / 10 := by dsimp only [δm]; rw [div_le_iff₀ hlog_pos]; linarith
    have hδ_logY : δm * Real.log Ym = 24 := by
      dsimp only [δm, Ym]; rw [Real.log_rpow hN_pos]; field_simp [hlog_pos.ne', hmR_pos.ne']
    have hrankin_m :
        ∑ a ∈ A5 m, g a * oddEuler a / (a : ℝ) ≤
          Real.exp (-(3 * (m : ℝ))) *
            ∑ a ∈ A5 m, g a * oddEuler a * (a : ℝ) ^ (δm - 1) := by
      rw [mul_sum]
      refine sum_le_sum fun a ha => ?_
      have ha_f := mem_filter.mp ha
      have ha1 := (mem_Icc.mp ha_f.1).1
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
      have hpow : (a : ℝ) ^ (-δm) ≤ Real.exp (-(3 * (m : ℝ))) := by
        calc
          (a : ℝ) ^ (-δm) ≤ ((N : ℝ) ^ (1 / 8 : ℝ)) ^ (-δm) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) ha_f.2.2.1.le (by linarith)
          _ = Real.exp (Real.log (N : ℝ) * ((1 / 8 : ℝ) * (-δm))) := by
            rw [← Real.rpow_mul hN_pos.le, Real.rpow_def_of_pos hN_pos]
          _ = Real.exp (-(3 * (m : ℝ))) := by
            congr 1; dsimp only [δm]; field_simp [hlog_pos.ne']; ring
      have hdiv_eq : (1 : ℝ) / (a : ℝ) = (a : ℝ) ^ (-δm) * (a : ℝ) ^ (δm - 1) := by
        rw [← Real.rpow_add ha_pos, show -δm + (δm - 1) = -1 by ring, Real.rpow_neg_one, one_div]
      have hga_nn := hg_nn a ha1
      have hoe_nn := (oddEuler_pos a).le
      calc
        g a * oddEuler a / (a : ℝ)
            = (a : ℝ) ^ (-δm) * (g a * oddEuler a * (a : ℝ) ^ (δm - 1)) := by
              rw [div_eq_mul_one_div, hdiv_eq]; ring
        _ ≤ Real.exp (-(3 * (m : ℝ))) * (g a * oddEuler a * (a : ℝ) ^ (δm - 1)) :=
            mul_le_mul_of_nonneg_right hpow (by positivity)
    have heuler_m :
        ∑ a ∈ A5 m, g a * oddEuler a * (a : ℝ) ^ (δm - 1) ≤
          Real.exp (34 * Real.exp 24 * 24 + 1000) *
            Real.exp (∑ p ∈ (Icc 1 N).filter Nat.Prime, g p / (p : ℝ)) := by
      have h1 := sum_mult_oddEuler_div_le g hg1 hg_mul hg_pp (Y := Ym) (δ := δm) (M_δ := 24)
        (Real.one_le_rpow hN1.le (by positivity)) hδ0 hδ1 hδ_logY.le (A5 m)
        (fun _ ha => (mem_Icc.mp (mem_filter.mp ha).1).1)
        (fun _ ha p hp => (mem_filter.mp ha).2.2.2 p hp)
      rw [hδ_logY] at h1
      have hYm_leN : Ym ≤ (N : ℝ) := by
        dsimp only [Ym]
        have h1m : 1 / (m : ℝ) ≤ 1 := by
          rw [div_le_one hmR_pos]; exact_mod_cast (by omega : 1 ≤ m)
        exact (Real.rpow_le_rpow_of_exponent_le hN1.le h1m).trans (Real.rpow_one _).le
      have hfl_leN : ⌊Ym⌋₊ ≤ N := Nat.floor_le_of_le (by exact_mod_cast hYm_leN)
      have hsum_sub :
          ∑ p ∈ (Icc 1 ⌊Ym⌋₊).filter Nat.Prime, g p / (p : ℝ) ≤
          ∑ p ∈ (Icc 1 N).filter Nat.Prime, g p / (p : ℝ) :=
        sum_le_sum_of_subset_of_nonneg
          (fun p hp => mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hp).1).1,
            (mem_Icc.mp (mem_filter.mp hp).1).2.trans hfl_leN⟩, (mem_filter.mp hp).2⟩)
          (fun p hp _ => div_nonneg (hg_nn p (mem_filter.mp hp).2.one_lt.le) (by positivity))
      refine h1.trans ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have h17_exp : (17 : ℝ) ^ m * Real.exp (-(3 * (m : ℝ))) ≤ (17 / 19 : ℝ) ^ m := by
      have hexp_m : Real.exp (-(3 * (m : ℝ))) = (Real.exp (-3 : ℝ)) ^ m := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have hexp_inv : Real.exp (-3 : ℝ) ≤ 1 / 19 := by
        rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h19_exp.le
      rw [hexp_m, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity)
        ((mul_le_mul_of_nonneg_left hexp_inv (by norm_num)).trans (by ring_nf; rfl)) m
    have hmain_m :
        (48 * Sfun N * ((N : ℝ) / Real.log (N : ℝ)) * (((m + 1 : ℕ) : ℝ) ^ 2 * (17 : ℝ) ^ m)) *
          (∑ a ∈ A5 m, g a * oddEuler a / (a : ℝ)) ≤
        (48 * Real.exp (34 * Real.exp 24 * 24 + 1000) * targetBound N g) *
          (((m + 1 : ℕ) : ℝ) ^ 2 * (17 / 19 : ℝ) ^ m) := by
      have hS := Sfun_pos N
      have hprod1 := hrankin_m.trans (mul_le_mul_of_nonneg_left heuler_m (Real.exp_pos _).le)
      calc
        _ ≤ (48 * Sfun N * ((N : ℝ) / Real.log (N : ℝ)) * (((m + 1 : ℕ) : ℝ) ^ 2 * (17 : ℝ) ^ m)) *
              (Real.exp (-(3 * (m : ℝ))) *
                (Real.exp (34 * Real.exp 24 * 24 + 1000) *
                  Real.exp (∑ p ∈ (Icc 1 N).filter Nat.Prime, g p / (p : ℝ)))) :=
            mul_le_mul_of_nonneg_left hprod1 (by positivity)
        _ = (48 * Real.exp (34 * Real.exp 24 * 24 + 1000) * targetBound N g) *
              (((m + 1 : ℕ) : ℝ) ^ 2 * ((17 : ℝ) ^ m * Real.exp (-(3 * (m : ℝ))))) := by
            unfold targetBound; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h17_exp (by positivity))
            (by unfold targetBound; positivity)
    have herr_m :
        (Real.log (N : ℝ) * (17 : ℝ) ^ m * (N : ℝ) ^ (1 / 4 : ℝ)) * ∑ a ∈ A5 m, g a ≤
          C_pow * (N : ℝ) ^ (221 / 400 : ℝ) * Real.log (N : ℝ) := by
      have h17_le : (17 : ℝ) ^ m ≤ (N : ℝ) ^ (1 / 80 : ℝ) := by
        calc
          (17 : ℝ) ^ m ≤ (Real.exp 3) ^ m := pow_le_pow_left₀ (by norm_num) (by linarith) m
          _ = Real.exp ((m : ℝ) * 3) := (Real.exp_nat_mul 3 m).symm
          _ ≤ Real.exp (Real.log (N : ℝ) * (1 / 80 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
          _ = (N : ℝ) ^ (1 / 80 : ℝ) := (Real.rpow_def_of_pos hN_pos _).symm
      have hsum_ga := sum_g_le_of_sub_Icc_rpow (A := A5 m) hN hCpow hg_pow (filter_subset _ _)
      have hcomb : (N : ℝ) ^ (1 / 80 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (29 / 100 : ℝ) =
          (N : ℝ) ^ (221 / 400 : ℝ) := by
        rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; norm_num
      have hsum_nn : 0 ≤ ∑ a ∈ A5 m, g a :=
        sum_nonneg fun a ha => hg_nn a (mem_Icc.mp (mem_filter.mp ha).1).1
      calc
        (Real.log (N : ℝ) * (17 : ℝ) ^ m * (N : ℝ) ^ (1 / 4 : ℝ)) * ∑ a ∈ A5 m, g a
            ≤ (Real.log (N : ℝ) * (N : ℝ) ^ (1 / 80 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) *
                (C_pow * (N : ℝ) ^ (29 / 100 : ℝ)) :=
              mul_le_mul
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left h17_le hlog_pos.le) (by positivity))
                hsum_ga hsum_nn (by positivity)
        _ = C_pow * ((N : ℝ) ^ (1 / 80 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (29 / 100 : ℝ)) *
              Real.log (N : ℝ) := by ring
        _ = C_pow * (N : ℝ) ^ (221 / 400 : ℝ) * Real.log (N : ℝ) := by rw [hcomb]
    linarith
  have hsum_all :
      ∑ m ∈ Icc 16 M, ∑ a ∈ A5 m, ∑ b ∈ B5 m a, vonMangoldt (N - a * b) * g (a * b) ≤
        (48 * Real.exp (34 * Real.exp 24 * 24 + 1000) * targetBound N g) *
          (∑ m ∈ Icc 16 M, ((m + 1 : ℕ) : ℝ) ^ 2 * (17 / 19 : ℝ) ^ m) +
        ((Icc 16 M).card : ℝ) * (C_pow * (N : ℝ) ^ (221 / 400 : ℝ) * Real.log (N : ℝ)) := by
    calc
      _ ≤ ∑ m ∈ Icc 16 M, _ := sum_le_sum hper_m
      _ = _ := by rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  have hgeom_sum : ∑ m ∈ Icc 16 M, ((m + 1 : ℕ) : ℝ) ^ 2 * (17 / 19 : ℝ) ^ m ≤ 24624 := by
    calc
      ∑ m ∈ Icc 16 M, ((m + 1 : ℕ) : ℝ) ^ 2 * (17 / 19 : ℝ) ^ m
          ≤ 1296 * ∑ m ∈ Icc 16 M, (18 / 19 : ℝ) ^ m := by
            rw [mul_sum]
            refine sum_le_sum fun m _ => ?_
            calc
              ((m + 1 : ℕ) : ℝ) ^ 2 * (17 / 19 : ℝ) ^ m
                  ≤ (1296 * (18 / 17 : ℝ) ^ m) * (17 / 19 : ℝ) ^ m :=
                    mul_le_mul_of_nonneg_right (sq_succ_le_geom m) (by positivity)
              _ = 1296 * ((18 / 17 : ℝ) * (17 / 19 : ℝ)) ^ m := by rw [mul_pow]; ring
              _ = 1296 * (18 / 19 : ℝ) ^ m := by norm_num
      _ ≤ 1296 * ∑ m ∈ range (M + 1), (18 / 19 : ℝ) ^ m :=
            mul_le_mul_of_nonneg_left
              (sum_le_sum_of_subset_of_nonneg
                (fun _ hm => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hm).2))
                (fun _ _ _ => by positivity)) (by norm_num)
      _ ≤ 1296 * (1 - (18 / 19 : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_left (geom_sum_le_inv (by norm_num) (by norm_num) (M + 1))
              (by norm_num)
      _ = 24624 := by norm_num
  have htb_nn : 0 ≤ targetBound N g := by unfold targetBound; have := Sfun_pos N; positivity
  have hmain_tot :
      (48 * Real.exp (34 * Real.exp 24 * 24 + 1000) * targetBound N g) *
        (∑ m ∈ Icc 16 M, ((m + 1 : ℕ) : ℝ) ^ 2 * (17 / 19 : ℝ) ^ m) ≤
      (48 * 24624 * Real.exp (34 * Real.exp 24 * 24 + 1000)) * targetBound N g := by
    calc
      _ ≤ (48 * Real.exp (34 * Real.exp 24 * 24 + 1000) * targetBound N g) * 24624 :=
          mul_le_mul_of_nonneg_left hgeom_sum (by positivity)
      _ = _ := by ring
  have herr_tot :
      ((Icc 16 M).card : ℝ) * (C_pow * (N : ℝ) ^ (221 / 400 : ℝ) * Real.log (N : ℝ)) ≤
        (C_pow * (3 / (179 / 400 : ℝ)) ^ 3) * targetBound N g := by
    have hcard_M : ((Icc 16 M).card : ℝ) ≤ Real.log (N : ℝ) :=
      (Nat.cast_le.mpr (by rw [Nat.card_Icc]; omega : (Icc 16 M).card ≤ M)).trans (by linarith)
    have hlog_b := rpow_mul_log_pow_le_div_log (x := (N : ℝ)) (α := 179 / 400) (k := 2) hN1 (by norm_num)
    have htarget := div_log_le_targetBound hN hg1 hg_mul hg_pp
    calc
      ((Icc 16 M).card : ℝ) * (C_pow * (N : ℝ) ^ (221 / 400 : ℝ) * Real.log (N : ℝ))
          ≤ Real.log (N : ℝ) * (C_pow * (N : ℝ) ^ (221 / 400 : ℝ) * Real.log (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_M (by positivity)
      _ = C_pow * ((N : ℝ) ^ (1 - (179 / 400 : ℝ)) * (Real.log (N : ℝ)) ^ 2) := by
            rw [show (1 - (179 / 400 : ℝ)) = 221 / 400 by norm_num]; ring
      _ ≤ C_pow * (((3 : ℝ) / (179 / 400 : ℝ)) ^ 3 * ((N : ℝ) / Real.log (N : ℝ))) :=
            mul_le_mul_of_nonneg_left (by simpa using hlog_b) hCpow.le
      _ = (C_pow * (3 / (179 / 400 : ℝ)) ^ 3) * ((N : ℝ) / Real.log (N : ℝ)) := by ring
      _ ≤ (C_pow * (3 / (179 / 400 : ℝ)) ^ 3) * targetBound N g :=
            mul_le_mul_of_nonneg_left htarget (by positivity)
  linarith

/-! ## Section 7: Main Shiu-Selberg theorem for shifted primes -/

theorem shiu_selberg_shifted_primes :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (g : ℕ → ℝ),
      2 ≤ N → Even N →
      g 1 = 1 →
      (∀ a b : ℕ, Nat.Coprime a b → g (a * b) = g a * g b) →
      (∀ p e : ℕ, Nat.Prime p → 1 ≤ e →
        0 ≤ g (p ^ e) ∧ g (p ^ e) ≤ 16 * ((51 / 50 : ℝ) ^ e)) →
      ∑ n ∈ (Finset.Ico 2 N).filter (fun n => Nat.Coprime n N),
          ArithmeticFunction.vonMangoldt (N - n) * g n ≤
        C * Sfun N * ((N : ℝ) / Real.log (N : ℝ)) *
          Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, g p / (p : ℝ)) := by
  classical
  obtain ⟨C_pow, hCpow_pos, hCpow⟩ := mult_le_rpow
  have hsm_pos := smoothConst_pos
  let C_small : ℝ := 5000 ^ 2 * C_pow * Real.exp 200
  let C_0a : ℝ := 2 * C_pow * (((1 + 2 : ℕ) : ℝ) / (1 - 4 / 100 - 1 / 2)) ^ (1 + 2)
  let C_0b : ℝ := 1 * C_pow * (((0 + 2 : ℕ) : ℝ) / (1 - 4 / 100 - 1 / 16)) ^ (0 + 2)
  let C_1 : ℝ := 1 * C_pow * (((0 + 2 : ℕ) : ℝ) / (1 - 4 / 100 - 1 / 4)) ^ (0 + 2)
  let C_2 : ℝ := (17 : ℝ) ^ 16 * 12 * 1024 * Real.exp 1000 +
    (17 : ℝ) ^ 16 * C_pow * (2 / (46 / 100 : ℝ)) ^ 2
  let C_3 : ℝ := 1 * C_pow * (((0 + 2 : ℕ) : ℝ) / (1 - 4 / 100 - 15 / 16)) ^ (0 + 2)
  let C_4 : ℝ := smoothConst * C_pow * (((0 + 2 : ℕ) : ℝ) / (1 - 4 / 100 - 29 / 32)) ^ (0 + 2)
  let C_5 : ℝ := 48 * 24624 * Real.exp (34 * Real.exp 24 * 24 + 1000) +
    C_pow * (3 / (179 / 400 : ℝ)) ^ 3
  let C_tot : ℝ := max C_small (C_0a + C_0b + C_1 + C_2 + C_3 + C_4 + C_5)
  refine ⟨C_tot, lt_of_lt_of_le (by positivity) (le_max_left _ _),
    fun N g hN hNe hg1 hg_mul hg_pp => ?_⟩
  rw [show C_tot * Sfun N * ((N : ℝ) / Real.log (N : ℝ)) *
      Real.exp (∑ p ∈ (Icc 1 N).filter Nat.Prime, g p / (p : ℝ)) =
      C_tot * targetBound N g by unfold targetBound; ring]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hg_nn : ∀ n : ℕ, 1 ≤ n → 0 ≤ g n := fun n hn => (hCpow g n hn hg1 hg_mul hg_pp).1
  have hg_pow : ∀ n : ℕ, 1 ≤ n → g n ≤ C_pow * (n : ℝ) ^ (4 / 100 : ℝ) :=
    fun n hn => (hCpow g n hn hg1 hg_mul hg_pp).2
  have htarget := div_log_le_targetBound hN hg1 hg_mul hg_pp
  have htb_nn : 0 ≤ targetBound N g := le_trans (by positivity) htarget
  let Sall := (Ico 2 N).filter (fun n : ℕ => Nat.Coprime n N)
  by_cases hlog_small : Real.log (N : ℝ) < 5000
  · have hN_le_exp : (N : ℝ) ≤ Real.exp 5000 := by
      have := Real.exp_le_exp.mpr hlog_small.le; rwa [Real.exp_log hN_pos] at this
    have hNrpow : (N : ℝ) ^ (4 / 100 : ℝ) ≤ Real.exp 200 :=
      (Real.rpow_le_rpow hN_pos.le hN_le_exp (by norm_num)).trans
        (by rw [← Real.exp_mul]; norm_num)
    have hcard_Sall : (Sall.card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (card_le_card (filter_subset _ _)).trans (by rw [Nat.card_Ico]; omega)
    have hterm : ∀ n ∈ Sall, vonMangoldt (N - n) * g n ≤
        Real.log (N : ℝ) * (C_pow * Real.exp 200) := fun n hn => by
      have hn_ico := mem_Ico.mp (mem_filter.mp hn).1
      have hlam : vonMangoldt (N - n) ≤ Real.log (N : ℝ) :=
        vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast (by omega : 0 < N - n))
          (by exact_mod_cast Nat.sub_le N n))
      have hgn : g n ≤ C_pow * Real.exp 200 :=
        (hg_pow n (by omega)).trans (mul_le_mul_of_nonneg_left
          ((Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn_ico.2.le) (by norm_num)).trans
            hNrpow) hCpow_pos.le)
      exact mul_le_mul hlam hgn (hg_nn n (by omega)) hlog_pos.le
    calc
      ∑ n ∈ Sall, vonMangoldt (N - n) * g n
          ≤ (Sall.card : ℝ) * (Real.log (N : ℝ) * (C_pow * Real.exp 200)) := by
            rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hterm
      _ ≤ (N : ℝ) * (Real.log (N : ℝ) * (C_pow * Real.exp 200)) :=
            mul_le_mul_of_nonneg_right hcard_Sall (by positivity)
      _ = (Real.log (N : ℝ)) ^ 2 * C_pow * Real.exp 200 * ((N : ℝ) / Real.log (N : ℝ)) := by
            field_simp [hlog_pos.ne']
      _ ≤ C_small * ((N : ℝ) / Real.log (N : ℝ)) := by
            dsimp only [C_small]; gcongr
      _ ≤ C_tot * targetBound N g :=
            (mul_le_mul_of_nonneg_left htarget (by positivity)).trans
              (mul_le_mul_of_nonneg_right (le_max_left _ _) htb_nn)
  · have hlogN : 5000 ≤ Real.log (N : ℝ) := not_lt.mp hlog_small
    let f : ℕ → ℝ := fun n => if n < N then vonMangoldt (N - n) * g n else 0
    have hf_nn : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n := fun n hn => by
      dsimp only [f]; split_ifs
      · exact mul_nonneg vonMangoldt_nonneg (hg_nn n hn)
      · exact le_rfl
    let S0a := Sall.filter (fun n : ℕ => ¬ Nat.Prime (N - n))
    let S0b := Sall.filter (fun n : ℕ =>
      Nat.Prime (N - n) ∧ ((N - n : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 16 : ℝ))
    let S1 := (Ico 2 N).filter (fun n : ℕ => (n : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ))
    let D0 := ⌊(N : ℝ) ^ (1 / 16 : ℝ)⌋₊
    let A2 := (Icc 1 ⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊).filter (fun a : ℕ => Nat.Coprime a N)
    let B2 : ℕ → Finset ℕ := fun a =>
      (Icc 1 (N / a)).filter (fun b : ℕ =>
        a * b < N ∧ Nat.Coprime a b ∧
        (∀ q ∈ b.primeFactors, (N : ℝ) ^ (1 / 16 : ℝ) < (q : ℝ)) ∧
        (∀ p ≤ D0, Nat.Prime p → ¬ ((p : ℤ) ∣ (b : ℤ) * ((N : ℤ) - (a : ℤ) * (b : ℤ)))))
    let S2 := A2.biUnion (fun a => (B2 a).image (fun b => a * b))
    let S3 := (Ico 2 N).filter (fun n : ℕ =>
      ∃ p e : ℕ, Nat.Prime p ∧ (p : ℝ) ≤ (N : ℝ) ^ (1 / 16 : ℝ) ∧
        p ^ e ∣ n ∧ (N : ℝ) ^ (1 / 8 : ℝ) < ((p ^ e : ℕ) : ℝ))
    let P240 := (Icc 1 ⌊Real.exp 240⌋₊).filter Nat.Prime
    let S4 := (Ico 2 N).filter (fun n : ℕ =>
      ∃ a b : ℕ, n = a * b ∧ 1 ≤ a ∧ 1 ≤ b ∧
        (N : ℝ) ^ (1 / 8 : ℝ) < (a : ℝ) ∧ a.primeFactors ⊆ P240)
    let M := ⌊Real.log (N : ℝ) / 240⌋₊
    let A5 : ℕ → Finset ℕ := fun m =>
      (Icc 1 ⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊).filter (fun a : ℕ =>
        Nat.Coprime a N ∧ (N : ℝ) ^ (1 / 8 : ℝ) < (a : ℝ) ∧
        ∀ p ∈ a.primeFactors, (p : ℝ) ≤ (N : ℝ) ^ (1 / (m : ℝ)))
    let B5 : ℕ → ℕ → Finset ℕ := fun m a =>
      (Icc 1 (N / a)).filter (fun b : ℕ =>
        a * b < N ∧ Nat.Coprime a b ∧
        (∀ q ∈ b.primeFactors, (N : ℝ) ^ (1 / ((m + 1 : ℕ) : ℝ)) < (q : ℝ)) ∧
        (∀ p ≤ ⌊(N : ℝ) ^ (1 / ((m + 1 : ℕ) : ℝ))⌋₊, Nat.Prime p →
          ¬ ((p : ℤ) ∣ (b : ℤ) * ((N : ℤ) - (a : ℤ) * (b : ℤ)))))
    let S5 := (Icc 16 M).biUnion (fun m =>
      (A5 m).biUnion (fun a => (B5 m a).image (fun b => a * b)))
    have hcover : Sall ⊆ S0a ∪ (S0b ∪ (S1 ∪ (S2 ∪ (S3 ∪ (S4 ∪ S5))))) := by
      intro n hn
      have hn_f := mem_filter.mp hn
      have hn_ico := mem_Ico.mp hn_f.1
      by_cases hpr : Nat.Prime (N - n)
      · by_cases hsmall_p : ((N - n : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 16 : ℝ)
        · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hn, hpr, hsmall_p⟩))
        · have hbig_p : (N : ℝ) ^ (1 / 16 : ℝ) < ((N - n : ℕ) : ℝ) := not_le.mp hsmall_p
          obtain ⟨a, b, rfl, ha1, hb1, hcop_ab, haX, hdisj⟩ :=
            exists_shiu_split (by omega : 1 ≤ n)
              (Real.one_le_rpow (x := (N : ℝ)) (z := 1 / 4) hN1.le (by norm_num))
          rcases hdisj with rfl | ⟨hb_gt1, ha_lt_pb, hpb_le_b, hprod_gt⟩
          · refine mem_union_right _ (mem_union_right _ (mem_union_left _ ?_))
            rw [mul_one] at hn_ico ⊢; exact mem_filter.mpr ⟨mem_Ico.mpr hn_ico, haX⟩
          · let pb := b.minFac
            let eb := b.factorization pb
            have hpb_pr : Nat.Prime pb := Nat.minFac_prime (by omega)
            have hcop_aN : Nat.Coprime a N := hn_f.2.coprime_dvd_left ⟨b, rfl⟩
            have ha_icc : a ∈ Icc 1 ⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊ :=
              mem_Icc.mpr ⟨ha1, Nat.le_floor haX⟩
            have hb_icc : b ∈ Icc 1 (N / a) :=
              mem_Icc.mpr ⟨hb1, (Nat.le_div_iff_mul_le (by omega : 0 < a)).mpr
                (by rw [mul_comm]; exact hn_ico.2.le)⟩
            have hsub_Z : (N : ℤ) - (a : ℤ) * (b : ℤ) = ((N - a * b : ℕ) : ℤ) := by
              have : a * b ≤ N := hn_ico.2.le; omega
            by_cases hpb_big : (N : ℝ) ^ (1 / 16 : ℝ) < (pb : ℝ)
            · refine mem_union_right _ (mem_union_right _ (mem_union_right _
                (mem_union_left _ (mem_biUnion.mpr ⟨a, mem_filter.mpr ⟨ha_icc, hcop_aN⟩,
                  mem_image.mpr ⟨b, mem_filter.mpr ⟨hb_icc, hn_ico.2, hcop_ab,
                    fun q hq => lt_of_lt_of_le hpb_big (Nat.cast_le.mpr (hpb_le_b q hq)),
                    ?_⟩, rfl⟩⟩))))
              intro p hpD hp_pr hdvd
              have hp_le16 : (p : ℝ) ≤ (N : ℝ) ^ (1 / 16 : ℝ) :=
                (Nat.cast_le.mpr hpD).trans (Nat.floor_le (by positivity))
              rcases (Nat.prime_iff_prime_int.mp hp_pr).dvd_or_dvd hdvd with hp_b | hp_sub
              · have hp_mem := Nat.mem_primeFactors.mpr
                  ⟨hp_pr, Int.natCast_dvd_natCast.mp hp_b, by omega⟩
                have := lt_of_lt_of_le hpb_big (Nat.cast_le.mpr (hpb_le_b p hp_mem))
                linarith
              · rw [hsub_Z] at hp_sub
                have hp_eq := (Nat.prime_dvd_prime_iff_eq hp_pr hpr).mp
                  (Int.natCast_dvd_natCast.mp hp_sub)
                rw [hp_eq] at hp_le16; linarith
            · have hpb_le16 : (pb : ℝ) ≤ (N : ℝ) ^ (1 / 16 : ℝ) := not_lt.mp hpb_big
              by_cases hpeb_big : (N : ℝ) ^ (1 / 8 : ℝ) < ((pb ^ eb : ℕ) : ℝ)
              · exact mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_union_right _
                  (mem_union_left _ (mem_filter.mpr ⟨mem_Ico.mpr hn_ico, pb, eb, hpb_pr,
                    hpb_le16, dvd_trans (Nat.ordProj_dvd b pb) ⟨a, by ring⟩, hpeb_big⟩)))))
              · have hpeb_le : ((pb ^ eb : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) := not_lt.mp hpeb_big
                have ha_gt8 : (N : ℝ) ^ (1 / 8 : ℝ) < (a : ℝ) := by
                  rw [Nat.cast_mul] at hprod_gt
                  have hsq : (N : ℝ) ^ (1 / 8 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) =
                      (N : ℝ) ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
                  exact lt_of_mul_lt_mul_right
                    (hsq.le.trans_lt (hprod_gt.trans_le
                      (mul_le_mul_of_nonneg_left hpeb_le (by positivity)))) (by positivity)
                by_cases hpb_240 : (pb : ℝ) ≤ Real.exp 240
                · refine mem_union_right _ (mem_union_right _ (mem_union_right _
                    (mem_union_right _ (mem_union_right _ (mem_union_left _
                      (mem_filter.mpr ⟨mem_Ico.mpr hn_ico, a, b, rfl, ha1, hb1, ha_gt8, ?_⟩))))))
                  intro p hp
                  have hp_pr := Nat.prime_of_mem_primeFactors hp
                  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp_pr.one_lt.le,
                    Nat.le_floor ((Nat.cast_le.mpr (ha_lt_pb p hp).le).trans hpb_240)⟩, hp_pr⟩
                · have hpb_gt240 : Real.exp 240 < (pb : ℝ) := not_le.mp hpb_240
                  have hlogpb_gt : 240 < Real.log (pb : ℝ) := by
                    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 240) hpb_gt240
                  have hlogpb_pos : 0 < Real.log (pb : ℝ) := by linarith
                  have hlogpb_le : Real.log (pb : ℝ) ≤ Real.log (N : ℝ) / 16 := by
                    have h := Real.log_le_log (by exact_mod_cast hpb_pr.pos) hpb_le16
                    rw [Real.log_rpow hN_pos] at h; linarith
                  let m := ⌊Real.log (N : ℝ) / Real.log (pb : ℝ)⌋₊
                  have hm16 : 16 ≤ m := by
                    refine Nat.le_floor ?_
                    rw [le_div_iff₀ hlogpb_pos]; push_cast; linarith
                  have hmM : m ≤ M :=
                    Nat.floor_mono (div_le_div_of_nonneg_left hlog_pos.le (by norm_num)
                      hlogpb_gt.le)
                  have hpb_le_Ym : (pb : ℝ) ≤ (N : ℝ) ^ (1 / (m : ℝ)) := by
                    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
                    have h1 := (le_div_iff₀ hlogpb_pos).mp (Nat.floor_le (by positivity) :
                      (m : ℝ) ≤ Real.log (N : ℝ) / Real.log (pb : ℝ))
                    refine (Real.log_le_log_iff (by exact_mod_cast hpb_pr.pos) (by positivity)).mp ?_
                    rw [Real.log_rpow hN_pos, one_div, mul_comm, ← div_eq_mul_inv,
                      le_div_iff₀ hm_pos]
                    linarith
                  have hpb_gt_Dm : (N : ℝ) ^ (1 / ((m + 1 : ℕ) : ℝ)) < (pb : ℝ) := by
                    have hdiv_lt : Real.log (N : ℝ) / Real.log (pb : ℝ) < ((m + 1 : ℕ) : ℝ) := by
                      push_cast; exact Nat.lt_floor_add_one _
                    have h1 := (div_lt_iff₀ hlogpb_pos).mp hdiv_lt
                    refine (Real.log_lt_log_iff (by positivity) (by exact_mod_cast hpb_pr.pos)).mp ?_
                    rw [Real.log_rpow hN_pos, one_div, mul_comm, ← div_eq_mul_inv,
                      div_lt_iff₀ (by positivity)]
                    linarith
                  refine mem_union_right _ (mem_union_right _ (mem_union_right _
                    (mem_union_right _ (mem_union_right _ (mem_union_right _
                      (mem_biUnion.mpr ⟨m, mem_Icc.mpr ⟨hm16, hmM⟩,
                        mem_biUnion.mpr ⟨a, mem_filter.mpr ⟨ha_icc, hcop_aN, ha_gt8,
                          fun p hp => (Nat.cast_le.mpr (ha_lt_pb p hp).le).trans hpb_le_Ym⟩,
                          mem_image.mpr ⟨b, mem_filter.mpr ⟨hb_icc, hn_ico.2, hcop_ab,
                            fun q hq => lt_of_lt_of_le hpb_gt_Dm (Nat.cast_le.mpr (hpb_le_b q hq)),
                            ?_⟩, rfl⟩⟩⟩))))))
                  intro p hpDm hp_pr hdvd
                  have hp_leDm : (p : ℝ) ≤ (N : ℝ) ^ (1 / ((m + 1 : ℕ) : ℝ)) :=
                    (Nat.cast_le.mpr hpDm).trans (Nat.floor_le (by positivity))
                  rcases (Nat.prime_iff_prime_int.mp hp_pr).dvd_or_dvd hdvd with hp_b | hp_sub
                  · have hp_mem := Nat.mem_primeFactors.mpr
                      ⟨hp_pr, Int.natCast_dvd_natCast.mp hp_b, by omega⟩
                    have := lt_of_lt_of_le hpb_gt_Dm (Nat.cast_le.mpr (hpb_le_b p hp_mem))
                    linarith
                  · rw [hsub_Z] at hp_sub
                    have hp_eq := (Nat.prime_dvd_prime_iff_eq hp_pr hpr).mp
                      (Int.natCast_dvd_natCast.mp hp_sub)
                    have h3 : (N : ℝ) ^ (1 / ((m + 1 : ℕ) : ℝ)) ≤ (N : ℝ) ^ (1 / 16 : ℝ) := by
                      refine Real.rpow_le_rpow_of_exponent_le hN1.le ?_
                      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
                      have : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm16
                      push_cast; linarith
                    rw [hp_eq] at hp_leDm; linarith
      · exact mem_union_left _ (mem_filter.mpr ⟨hn, hpr⟩)
    have hpos_of_ab : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ a * b := fun _ _ ha hb =>
      Nat.mul_pos (by omega) (by omega)
    have hpos_union : ∀ n ∈ S0a ∪ (S0b ∪ (S1 ∪ (S2 ∪ (S3 ∪ (S4 ∪ S5))))), 1 ≤ n := by
      intro n hn
      rcases mem_union.mp hn with h | hn
      · have := (mem_Ico.mp (mem_filter.mp (mem_filter.mp h).1).1).1; omega
      rcases mem_union.mp hn with h | hn
      · have := (mem_Ico.mp (mem_filter.mp (mem_filter.mp h).1).1).1; omega
      rcases mem_union.mp hn with h | hn
      · have := (mem_Ico.mp (mem_filter.mp h).1).1; omega
      rcases mem_union.mp hn with h | hn
      · obtain ⟨a, ha, hab⟩ := mem_biUnion.mp h
        obtain ⟨b, hb, rfl⟩ := mem_image.mp hab
        exact hpos_of_ab a b (mem_Icc.mp (mem_filter.mp ha).1).1 (mem_Icc.mp (mem_filter.mp hb).1).1
      rcases mem_union.mp hn with h | hn
      · have := (mem_Ico.mp (mem_filter.mp h).1).1; omega
      rcases mem_union.mp hn with h | h
      · have := (mem_Ico.mp (mem_filter.mp h).1).1; omega
      · obtain ⟨_, _, hm⟩ := mem_biUnion.mp h
        obtain ⟨a, ha, hab⟩ := mem_biUnion.mp hm
        obtain ⟨b, hb, rfl⟩ := mem_image.mp hab
        exact hpos_of_ab a b (mem_Icc.mp (mem_filter.mp ha).1).1 (mem_Icc.mp (mem_filter.mp hb).1).1
    have hsplit_sum :
        ∑ n ∈ Sall, f n ≤
          ∑ n ∈ S0a, f n + ∑ n ∈ S0b, f n + ∑ n ∈ S1, f n +
          ∑ n ∈ S2, f n + ∑ n ∈ S3, f n + ∑ n ∈ S4, f n + ∑ n ∈ S5, f n := by
      have h0 := sum_le_sum_of_subset_of_nonneg hcover fun n hn _ => hf_nn n (hpos_union n hn)
      have h1 := sum_union_le_real S0a _ f fun n hn => hf_nn n (hpos_union n hn)
      have h2 := sum_union_le_real S0b _ f fun n hn => hf_nn n (hpos_union n (mem_union_right _ hn))
      have h3 := sum_union_le_real S1 _ f fun n hn =>
        hf_nn n (hpos_union n (mem_union_right _ (mem_union_right _ hn)))
      have h4 := sum_union_le_real S2 _ f fun n hn =>
        hf_nn n (hpos_union n (mem_union_right _ (mem_union_right _ (mem_union_right _ hn))))
      have h5 := sum_union_le_real S3 _ f fun n hn =>
        hf_nn n (hpos_union n (mem_union_right _ (mem_union_right _
          (mem_union_right _ (mem_union_right _ hn)))))
      have h6 := sum_union_le_real S4 S5 f fun n hn =>
        hf_nn n (hpos_union n (mem_union_right _ (mem_union_right _
          (mem_union_right _ (mem_union_right _ (mem_union_right _ hn))))))
      linarith
    have hsum_eq_lt : ∀ T : Finset ℕ, (∀ n ∈ T, n < N) →
        ∑ n ∈ T, f n = ∑ n ∈ T, vonMangoldt (N - n) * g n := fun T hT =>
      sum_congr rfl fun n hn => by simp [f, hT n hn]
    have hb0a : ∑ n ∈ S0a, f n ≤ C_0a * targetBound N g := by
      rw [hsum_eq_lt S0a fun n hn => (mem_Ico.mp (mem_filter.mp (mem_filter.mp hn).1).1).2]
      let S0a_s := S0a.filter (fun n : ℕ => IsPrimePow (N - n))
      have hsupp : ∑ n ∈ S0a, vonMangoldt (N - n) * g n = ∑ n ∈ S0a_s, vonMangoldt (N - n) * g n := by
        conv_rhs => dsimp only [S0a_s]; rw [sum_filter]
        refine sum_congr rfl fun n _ => ?_
        split_ifs with hpp
        · rfl
        · simp [vonMangoldt_apply, hpp]
      rw [hsupp]
      have hsqrt : (Nat.sqrt N : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
        refine le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by positivity) ?_
        have hrhs : ((N : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = (N : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; norm_num
        rw [hrhs]
        have hsq : ((Nat.sqrt N * Nat.sqrt N : ℕ) : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast Nat.sqrt_le N
        push_cast at hsq; linarith
      have hc : (S0a_s.card : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ 1 := by
        calc
          (S0a_s.card : ℝ) ≤ (Nat.sqrt N : ℝ) * (⌊2 * Real.log (N : ℝ)⌋₊ : ℝ) := by
            rw [← Nat.cast_mul]; exact_mod_cast card_piece0a_supp_le (N := N)
          _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (2 * Real.log (N : ℝ)) :=
            mul_le_mul hsqrt (Nat.floor_le (by positivity)) (by positivity) (by positivity)
          _ = 2 * (N : ℝ) ^ (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ 1 := by ring
      exact (sum_vonMangoldt_le_of_card hN hCpow_pos (by norm_num) (by norm_num)
        (fun n hn => by
          have := mem_Ico.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hn).1).1).1; omega)
        hg_nn hg_pow hc).trans (mul_le_mul_of_nonneg_left htarget (by positivity))
    have hb0b : ∑ n ∈ S0b, f n ≤ C_0b * targetBound N g := by
      rw [hsum_eq_lt S0b fun n hn => (mem_Ico.mp (mem_filter.mp (mem_filter.mp hn).1).1).2]
      have hsub : S0b ⊆ (Icc 1 ⌊(N : ℝ) ^ (1 / 16 : ℝ)⌋₊).image (fun k => N - k) := fun n hn => by
        have h1 := mem_filter.mp hn
        have hi := mem_Ico.mp (mem_filter.mp h1.1).1
        exact mem_image.mpr ⟨N - n, mem_Icc.mpr ⟨by omega, Nat.le_floor h1.2.2⟩, by omega⟩
      have hc : (S0b.card : ℝ) ≤ 1 * (N : ℝ) ^ (1 / 16 : ℝ) * (Real.log (N : ℝ)) ^ 0 := by
        simpa using (Nat.cast_le.mpr ((card_le_card hsub).trans
          (card_image_le.trans (by simp [Nat.card_Icc])))).trans (Nat.floor_le (by positivity))
      exact (sum_vonMangoldt_le_of_card hN hCpow_pos (by norm_num) (by norm_num)
        (fun n hn => by have := mem_Ico.mp (mem_filter.mp (mem_filter.mp hn).1).1; omega)
        hg_nn hg_pow hc).trans (mul_le_mul_of_nonneg_left htarget (by positivity))
    have hb1 : ∑ n ∈ S1, f n ≤ C_1 * targetBound N g := by
      rw [hsum_eq_lt S1 fun n hn => (mem_Ico.mp (mem_filter.mp hn).1).2]
      have hsub : S1 ⊆ Icc 1 ⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊ := fun n hn => by
        have h1 := mem_filter.mp hn
        exact mem_Icc.mpr ⟨by have := (mem_Ico.mp h1.1).1; omega, Nat.le_floor h1.2⟩
      have hc : (S1.card : ℝ) ≤ 1 * (N : ℝ) ^ (1 / 4 : ℝ) * (Real.log (N : ℝ)) ^ 0 := by
        simpa using (Nat.cast_le.mpr ((card_le_card hsub).trans
          (by simp [Nat.card_Icc]))).trans (Nat.floor_le (by positivity))
      exact (sum_vonMangoldt_le_of_card hN hCpow_pos (by norm_num) (by norm_num)
        (fun n hn => by have := mem_Ico.mp (mem_filter.mp hn).1; omega)
        hg_nn hg_pow hc).trans (mul_le_mul_of_nonneg_left htarget (by positivity))
    have hb2 : ∑ n ∈ S2, f n ≤ C_2 * targetBound N g := by
      have hbi : ∑ n ∈ S2, f n ≤ ∑ a ∈ A2, ∑ b ∈ B2 a, vonMangoldt (N - a * b) * g (a * b) :=
        (sum_biUnion_le_real A2 _ f fun a ha n hn => by
          obtain ⟨b, hb, rfl⟩ := mem_image.mp hn
          exact hf_nn _ (hpos_of_ab a b (mem_Icc.mp (mem_filter.mp ha).1).1
            (mem_Icc.mp (mem_filter.mp hb).1).1)).trans <| by
          refine le_of_eq (sum_congr rfl fun a ha => ?_)
          have ha1 := (mem_Icc.mp (mem_filter.mp ha).1).1
          rw [sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left (by omega) h)]
          exact sum_congr rfl fun b hb => by simp [f, (mem_filter.mp hb).2.1]
      exact hbi.trans (piece2_bound hN hNe hlogN hCpow_pos hg1 hg_mul hg_pp hg_pow)
    have hb3 : ∑ n ∈ S3, f n ≤ C_3 * targetBound N g := by
      rw [hsum_eq_lt S3 fun n hn => (mem_Ico.mp (mem_filter.mp hn).1).2]
      have hc : (S3.card : ℝ) ≤ 1 * (N : ℝ) ^ (15 / 16 : ℝ) * (Real.log (N : ℝ)) ^ 0 := by
        rw [one_mul, pow_zero, mul_one]; exact card_piece3_le hN
      exact (sum_vonMangoldt_le_of_card hN hCpow_pos (by norm_num) (by norm_num)
        (fun n hn => by have := mem_Ico.mp (mem_filter.mp hn).1; omega)
        hg_nn hg_pow hc).trans (mul_le_mul_of_nonneg_left htarget (by positivity))
    have hb4 : ∑ n ∈ S4, f n ≤ C_4 * targetBound N g := by
      rw [hsum_eq_lt S4 fun n hn => (mem_Ico.mp (mem_filter.mp hn).1).2]
      have hc : (S4.card : ℝ) ≤ smoothConst * (N : ℝ) ^ (29 / 32 : ℝ) * (Real.log (N : ℝ)) ^ 0 := by
        rw [pow_zero, mul_one]; exact card_piece4_le hN
      exact (sum_vonMangoldt_le_of_card hN hCpow_pos hsm_pos.le (by norm_num)
        (fun n hn => by have := mem_Ico.mp (mem_filter.mp hn).1; omega)
        hg_nn hg_pow hc).trans (mul_le_mul_of_nonneg_left htarget (by positivity))
    have hb5 : ∑ n ∈ S5, f n ≤ C_5 * targetBound N g := by
      have hbi : ∑ n ∈ S5, f n ≤
          ∑ m ∈ Icc 16 M, ∑ a ∈ A5 m, ∑ b ∈ B5 m a, vonMangoldt (N - a * b) * g (a * b) := by
        calc
          ∑ n ∈ S5, f n ≤ ∑ m ∈ Icc 16 M,
              ∑ n ∈ (A5 m).biUnion (fun a => (B5 m a).image (fun b => a * b)), f n :=
            sum_biUnion_le_real (Icc 16 M) _ f fun _ _ n hn => by
              obtain ⟨a, ha, hab⟩ := mem_biUnion.mp hn
              obtain ⟨b, hb, rfl⟩ := mem_image.mp hab
              exact hf_nn _ (hpos_of_ab a b (mem_Icc.mp (mem_filter.mp ha).1).1
                (mem_Icc.mp (mem_filter.mp hb).1).1)
          _ ≤ ∑ m ∈ Icc 16 M, ∑ a ∈ A5 m, ∑ n ∈ (B5 m a).image (fun b => a * b), f n :=
            sum_le_sum fun m _ => sum_biUnion_le_real (A5 m) _ f fun a ha n hn => by
              obtain ⟨b, hb, rfl⟩ := mem_image.mp hn
              exact hf_nn _ (hpos_of_ab a b (mem_Icc.mp (mem_filter.mp ha).1).1
                (mem_Icc.mp (mem_filter.mp hb).1).1)
          _ = ∑ m ∈ Icc 16 M, ∑ a ∈ A5 m, ∑ b ∈ B5 m a, vonMangoldt (N - a * b) * g (a * b) :=
            sum_congr rfl fun _ _ => sum_congr rfl fun a ha => by
              have ha1 := (mem_Icc.mp (mem_filter.mp ha).1).1
              rw [sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left (by omega) h)]
              exact sum_congr rfl fun b hb => by simp [f, (mem_filter.mp hb).2.1]
      exact hbi.trans (piece5_bound hN hNe hlogN hCpow_pos hg1 hg_mul hg_pp hg_pow)
    have hsum_C : (C_0a + C_0b + C_1 + C_2 + C_3 + C_4 + C_5) * targetBound N g ≤
        C_tot * targetBound N g :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) htb_nn
    rw [← hsum_eq_lt Sall fun n hn => (mem_Ico.mp (mem_filter.mp hn).1).2]
    linarith only [hsplit_sum, hb0a, hb0b, hb1, hb2, hb3, hb4, hb5, hsum_C]

end Conjectures.Goldbach.AlpogeAquilaHighRank
