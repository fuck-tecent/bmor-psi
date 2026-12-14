import Conjectures.Goldbach.Merikoski2020NormalizedPrimeGapLimitPoints4tuple.PairPos
import Conjectures.Goldbach.Merikoski2020NormalizedPrimeGapLimitPoints4tuple.PairLossBox

open Finset BigOperators
open scoped Classical

namespace Merikoski4

/-!
Loss bounds for the sub-4 pair upper sieve:
1. `T_loss_nonsqf_upper`: non-squarefree `n + h j` divisible by `p^2` (`p > X^{1/25}`).
2. `sum_prime_recip_Ioc_le`: upper bound on `∑_{p ∈ (X^α, X^β]} 1/p` from Mertens.
3. `T_loss_rect_upper`: unified `k`-dimensional geometric-box upper bound for `r = k + 1` prime products (`k = 3, 4`).
-/

/-- Upper bound `Real.log y < c` from `y < (1 + c / 16) ^ 16`. -/
lemma log_lt_of_lt_pow16 {c y : ℝ} (hc0 : 0 ≤ c) (hy0 : 0 < y) (hy : y < (1 + c / 16) ^ 16) :
    Real.log y < c := by
  have h1 : (1 + c / 16) ^ 16 ≤ Real.exp c := by
    have ha : 1 + c / 16 ≤ Real.exp (c / 16) := by linarith [Real.add_one_le_exp (c / 16)]
    have hp := pow_le_pow_left₀ (by linarith) ha 16
    rw [← Real.exp_nat_mul] at hp
    have hce : ((16 : ℕ) : ℝ) * (c / 16) = c := by push_cast; ring
    rwa [hce] at hp
  have hlt := Real.log_lt_log hy0 (lt_of_lt_of_le hy h1)
  rwa [Real.log_exp] at hlt

/-- Mertens upper bound on `∑_{p ∈ (⌊X^α⌋₊, ⌊X^β⌋₊]} 1/p ≤ log(β/α) + 1/5000` for large `X`. -/
lemma sum_prime_recip_Ioc_le {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (hβ : β ≤ 1) :
    ∃ X0 : ℕ, 100 ≤ X0 ∧ ∀ X : ℕ, X0 ≤ X →
      (∑ p ∈ (Finset.Ioc (Nat.floor ((X : ℝ) ^ α)) (Nat.floor ((X : ℝ) ^ β))).filter Nat.Prime,
        (1 : ℝ) / (p : ℝ)) ≤ Real.log (β / α) + 1 / (5000 : ℝ) := by
  set C := ChenMertens.mertensC
  have hC_pos : 0 < C := ChenMertens.mertensC_pos
  set L0 : ℝ := max (4 / α) (10 ^ 5 * C / α)
  set X0 : ℕ := max 100 (Nat.ceil (Real.exp L0))
  refine ⟨X0, le_max_left _ _, fun X hX => ?_⟩
  have hX100 : 100 ≤ X := (le_max_left _ _).trans hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hlogX_ge : L0 ≤ Real.log (X : ℝ) :=
    (Real.log_exp L0).symm.trans_le (Real.log_le_log (Real.exp_pos _)
      ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hX)))
  set z0 : ℝ := (X : ℝ) ^ α
  set z1 : ℝ := (X : ℝ) ^ β
  have hlogz0 : Real.log z0 = α * Real.log (X : ℝ) := Real.log_rpow hXpos _
  have hlogz1 : Real.log z1 = β * Real.log (X : ℝ) := Real.log_rpow hXpos _
  have hlogz0_ge4 : 4 ≤ Real.log z0 := by
    have h1 : 4 / α ≤ Real.log (X : ℝ) := (le_max_left _ _).trans hlogX_ge
    rw [hlogz0]; exact (div_le_iff₀ hα).mp h1 |> fun h => by linarith
  have hz0_ge2 : 2 ≤ z0 := by
    have he := Real.exp_le_exp.mpr hlogz0_ge4
    rw [Real.exp_log (Real.rpow_pos_of_pos hXpos _)] at he
    have h2 : (2 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    linarith
  have hz0_le_z1 : z0 ≤ z1 := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ X by omega)) hαβ.le
  have hz1_ge2 : 2 ≤ z1 := hz0_ge2.trans hz0_le_z1
  have hm0 := ChenMertens.mertens_reciprocal_sum_explicit hz0_ge2
  have hm1 := ChenMertens.mertens_reciprocal_sum_explicit hz1_ge2
  have hlogX_pos : 0 < Real.log (X : ℝ) :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < 4 / α) ((le_max_left _ _).trans hlogX_ge)
  have hβ0 : 0 < β := hα.trans hαβ
  have hlog_ratio : Real.log (Real.log z1) - Real.log (Real.log z0) = Real.log (β / α) := by
    rw [← Real.log_div (by rw [hlogz1]; positivity) (by rw [hlogz0]; positivity), hlogz1, hlogz0]
    congr 1; field_simp [hlogX_pos.ne']
  have herr0 : C / Real.log z0 ≤ 1 / (10000 : ℝ) := by
    rw [hlogz0, div_le_iff₀ (by positivity)]
    have h1 : 10 ^ 5 * C / α ≤ Real.log (X : ℝ) := (le_max_right _ _).trans hlogX_ge
    have h2 := (div_le_iff₀ hα).mp h1
    linarith
  have herr1 : C / Real.log z1 ≤ 1 / (10000 : ℝ) :=
    (div_le_div_of_nonneg_left hC_pos.le (by rw [hlogz0]; positivity)
      (Real.log_le_log (by linarith) hz0_le_z1)).trans herr0
  have hdiff_eq : ChenMertens.primeRecipSum z1 - ChenMertens.primeRecipSum z0 =
      ∑ p ∈ (Finset.Ioc (Nat.floor z0) (Nat.floor z1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    unfold ChenMertens.primeRecipSum
    have hsub : (Finset.range (Nat.floor z0 + 1)).filter Nat.Prime ⊆ (Finset.range (Nat.floor z1 + 1)).filter Nat.Prime :=
      Finset.filter_subset_filter _ (Finset.range_mono (Nat.add_le_add_right (Nat.floor_mono hz0_le_z1) 1))
    rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext p; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, hp⟩, hnot⟩
      exact ⟨⟨by by_contra hle; exact hnot ⟨by omega, hp⟩, by omega⟩, hp⟩
    · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨by omega, hp⟩, fun ⟨h3, _⟩ => by omega⟩
  rw [abs_le] at hm0 hm1
  linarith

/-- Non-squarefree loss bound: `n ∈ Icc X (2*X)` with `∃ p > X^{1/25}, p^2 ∣ n + h j`. -/
lemma T_loss_nonsqf_upper {K R W X v0 : ℕ} {h : Fin K → ℕ} {i j : Fin K}
    (hX : 10 ^ 6 ≤ X) (hhj : h j ≤ X) (hX25 : (100 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 25))
    (lam : (Fin K → ℕ) → ℝ) {B : ℝ} (hB_nn : 0 ≤ B)
    (hB : ∀ d ∈ TZPS.TupleBox K R W, |lam d| ≤ B) :
    (∑ n ∈ ((Finset.Icc X (2 * X)).filter (fun n => n % W = v0 % W ∨ True)).filter
        (fun n => ∃ p : ℕ, p.Prime ∧ (X : ℝ) ^ ((1 : ℝ) / 25) < (p : ℝ) ∧ p ^ 2 ∣ n + h j),
        wPair R W h i j lam n) ≤
      10 * (X : ℝ) ^ ((24 : ℝ) / 25) * ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hw_bd : ∀ n, wPair R W h i j lam n ≤ ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 := fun n => by
    unfold wPair
    have h1 : |∑ d ∈ (TZPS.TupleBox K R W).filter (fun d => d i = 1 ∧ d j = 1),
        if ∀ ℓ : Fin K, d ℓ ∣ n + h ℓ then lam d else 0| ≤ ((TZPS.TupleBox K R W).card : ℝ) * B := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ _d ∈ (TZPS.TupleBox K R W).filter (fun d => d i = 1 ∧ d j = 1), B :=
            Finset.sum_le_sum fun d hd => by split_ifs; exact hB d (Finset.mem_filter.mp hd).1; simp [hB_nn]
        _ = (((TZPS.TupleBox K R W).filter (fun d => d i = 1 ∧ d j = 1)).card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((TZPS.TupleBox K R W).card : ℝ) * B :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) hB_nn
    have hsq := sq_le_sq.mpr (h1.trans_eq (abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hB_nn)).symm)
    rwa [mul_pow] at hsq
  set Sbad := ((Finset.Icc X (2 * X)).filter (fun n => n % W = v0 % W ∨ True)).filter
    (fun n => ∃ p : ℕ, p.Prime ∧ (X : ℝ) ^ ((1 : ℝ) / 25) < (p : ℝ) ∧ p ^ 2 ∣ n + h j)
  have hcard_le : (Sbad.card : ℝ) ≤ 10 * (X : ℝ) ^ ((24 : ℝ) / 25) := by
    set P0 := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 25)) + 1
    set P1 := Nat.sqrt (3 * X)
    have hP0_ge : 100 ≤ P0 := by
      have : 100 ≤ Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 25)) := Nat.le_floor hX25
      omega
    have hcov : Sbad ⊆ (Finset.Icc P0 P1).biUnion (fun p => (Finset.Icc X (2 * X)).filter (fun n => p ^ 2 ∣ n + h j)) := by
      intro n hn
      obtain ⟨hn1, p, hpp, hp_lo, hpdvd⟩ := Finset.mem_filter.mp hn
      have hnI := (Finset.mem_filter.mp hn1).1
      have hnhj_le : n + h j ≤ 3 * X := by have := (Finset.mem_Icc.mp hnI).2; omega
      have hnhj_pos : 0 < n + h j := by have := (Finset.mem_Icc.mp hnI).1; omega
      have hp2_le : p ^ 2 ≤ 3 * X := (Nat.le_of_dvd hnhj_pos hpdvd).trans hnhj_le
      have hp_le_P1 : p ≤ P1 := Nat.le_sqrt.mpr (by rw [← sq]; exact hp2_le)
      have hp_ge_P0 : P0 ≤ p := by
        have hfl : Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 25)) < p :=
          (Nat.floor_lt (Real.rpow_nonneg hXpos.le _)).mpr hp_lo
        omega
      exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_Icc.mpr ⟨hp_ge_P0, hp_le_P1⟩, Finset.mem_filter.mpr ⟨hnI, hpdvd⟩⟩
    have hper_p : ∀ p ∈ Finset.Icc P0 P1,
        (((Finset.Icc X (2 * X)).filter (fun n => p ^ 2 ∣ n + h j)).card : ℝ) ≤ 3 * (X : ℝ) / (p : ℝ) ^ 2 + 1 := fun p hp => by
      have hp_pos : 0 < p := by have := (Finset.mem_Icc.mp hp).1; omega
      have hp2_pos : 0 < p ^ 2 := pow_pos hp_pos 2
      have hsub : ((Finset.Icc X (2 * X)).filter (fun n => p ^ 2 ∣ n + h j)).image (fun n => (n + h j) / p ^ 2) ⊆
          Finset.Icc 1 (3 * X / p ^ 2) := by
        intro k hk; obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
        obtain ⟨hnI, hdvd⟩ := Finset.mem_filter.mp hn
        have h1 : 1 ≤ n + h j := by have := (Finset.mem_Icc.mp hnI).1; omega
        have h2 : n + h j ≤ 3 * X := by have := (Finset.mem_Icc.mp hnI).2; omega
        exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h1 hdvd) hp2_pos, Nat.div_le_div_right h2⟩
      have hinj : Set.InjOn (fun n => (n + h j) / p ^ 2) (((Finset.Icc X (2 * X)).filter (fun n => p ^ 2 ∣ n + h j)) : Set ℕ) := by
        intro n1 hn1 n2 hn2 heq
        have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hn1)).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hn2)).2
        have hm := congrArg (p ^ 2 * ·) heq; dsimp only at hm
        rw [Nat.mul_div_cancel' h1, Nat.mul_div_cancel' h2] at hm; omega
      have hcnat : ((Finset.Icc X (2 * X)).filter (fun n => p ^ 2 ∣ n + h j)).card ≤ 3 * X / p ^ 2 := by
        rw [← Finset.card_image_of_injOn hinj]
        have hc := Finset.card_le_card hsub; rw [Nat.card_Icc] at hc
        exact hc.trans_eq (Nat.add_sub_cancel _ 1)
      have hdiv : ((3 * X / p ^ 2 : ℕ) : ℝ) ≤ 3 * (X : ℝ) / (p : ℝ) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self (3 * X) (p ^ 2)
      linarith [show (((Finset.Icc X (2 * X)).filter (fun n => p ^ 2 ∣ n + h j)).card : ℝ) ≤ ((3 * X / p ^ 2 : ℕ) : ℝ) by exact_mod_cast hcnat]
    have hsum_bd : (Sbad.card : ℝ) ≤ 3 * (X : ℝ) * (∑ p ∈ Finset.Icc P0 P1, (1 : ℝ) / (p : ℝ) ^ 2) + (P1 : ℝ) := by
      have hc1 := (Finset.card_le_card hcov).trans Finset.card_biUnion_le
      have hR : (Sbad.card : ℝ) ≤ ∑ p ∈ Finset.Icc P0 P1, (((Finset.Icc X (2 * X)).filter (fun n => p ^ 2 ∣ n + h j)).card : ℝ) := by
        exact_mod_cast hc1
      have h2 := hR.trans (Finset.sum_le_sum hper_p)
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at h2
      have hcardP : ((Finset.Icc P0 P1).card : ℝ) ≤ (P1 : ℝ) := by
        rw [Nat.card_Icc]; exact_mod_cast (show P1 + 1 - P0 ≤ P1 by omega)
      have hrew : (∑ p ∈ Finset.Icc P0 P1, 3 * (X : ℝ) / (p : ℝ) ^ 2) =
          3 * (X : ℝ) * ∑ p ∈ Finset.Icc P0 P1, (1 : ℝ) / (p : ℝ) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring
      linarith
    have hinv_sq : (∑ p ∈ Finset.Icc P0 P1, (1 : ℝ) / (p : ℝ) ^ 2) ≤ 2 / (X : ℝ) ^ ((1 : ℝ) / 25) := by
      by_cases hP : P0 ≤ P1
      · have hpt : ∀ m ∈ Finset.Icc P0 P1, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / ((m : ℝ) - 1) - 1 / (m : ℝ) := fun m hm => by
          have hmR : (100 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hP0_ge.trans (Finset.mem_Icc.mp hm).1
          rw [show 1 / ((m : ℝ) - 1) - 1 / (m : ℝ) = 1 / ((m : ℝ) * ((m : ℝ) - 1)) by
            field_simp [show (m : ℝ) ≠ 0 by linarith, show (m : ℝ) - 1 ≠ 0 by linarith]; ring]
          exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
        have htele : ∀ k : ℕ, P0 ≤ k → (∑ m ∈ Finset.Icc P0 k, (1 / ((m : ℝ) - 1) - 1 / (m : ℝ))) = 1 / ((P0 : ℝ) - 1) - 1 / (k : ℝ) := fun k hk => by
          induction k, hk using Nat.le_induction with
          | base => simp
          | succ n hn ih =>
            rw [show Finset.Icc P0 (n + 1) = insert (n + 1) (Finset.Icc P0 n) by ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
                Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]; push_cast; ring
        have h1 := (Finset.sum_le_sum hpt).trans_eq (htele P1 hP)
        have hP0_sub : (X : ℝ) ^ ((1 : ℝ) / 25) / 2 ≤ (P0 : ℝ) - 1 := by
          have hfl : (X : ℝ) ^ ((1 : ℝ) / 25) - 1 < (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 25)) : ℝ) := Nat.sub_one_lt_floor _
          dsimp only [P0]; push_cast; linarith
        have hdiv : 1 / ((P0 : ℝ) - 1) ≤ 2 / (X : ℝ) ^ ((1 : ℝ) / 25) := by
          have h := one_div_le_one_div_of_le (by positivity : 0 < (X : ℝ) ^ ((1 : ℝ) / 25) / 2) hP0_sub
          linarith [show 1 / ((X : ℝ) ^ ((1 : ℝ) / 25) / 2) = 2 / (X : ℝ) ^ ((1 : ℝ) / 25) by ring]
        have hP1_nn : (0 : ℝ) ≤ 1 / (P1 : ℝ) := by positivity
        linarith
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
    have hP1_le : (P1 : ℝ) ≤ 2 * (X : ℝ) ^ ((24 : ℝ) / 25) := by
      have hsq : (P1 : ℝ) ^ 2 ≤ 3 * (X : ℝ) := by exact_mod_cast (by rw [sq]; exact Nat.sqrt_le (3 * X))
      have h1 : (P1 : ℝ) ≤ Real.sqrt (3 * (X : ℝ)) := by
        rw [← Real.sqrt_sq (Nat.cast_nonneg P1)]; exact Real.sqrt_le_sqrt hsq
      have h2 : Real.sqrt (3 * (X : ℝ)) ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (X : ℝ)]
        have : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hXpos.le _)
      have h3 : (X : ℝ) ^ ((1 : ℝ) / 2) ≤ (X : ℝ) ^ ((24 : ℝ) / 25) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ X by omega)) (by norm_num)
      linarith
    have hmul : 3 * (X : ℝ) * (∑ p ∈ Finset.Icc P0 P1, (1 : ℝ) / (p : ℝ) ^ 2) ≤ 6 * (X : ℝ) ^ ((24 : ℝ) / 25) := by
      have h1 := mul_le_mul_of_nonneg_left hinv_sq (by positivity : 0 ≤ 3 * (X : ℝ))
      refine h1.trans_eq ?_
      have hdiv : (X : ℝ) / (X : ℝ) ^ ((1 : ℝ) / 25) = (X : ℝ) ^ ((24 : ℝ) / 25) := by
        calc (X : ℝ) / (X : ℝ) ^ ((1 : ℝ) / 25) = (X : ℝ) ^ (1 : ℝ) / (X : ℝ) ^ ((1 : ℝ) / 25) := by rw [Real.rpow_one]
          _ = (X : ℝ) ^ ((1 : ℝ) - 1 / 25) := (Real.rpow_sub hXpos _ _).symm
          _ = (X : ℝ) ^ ((24 : ℝ) / 25) := by norm_num
      linarith [show 3 * (X : ℝ) * (2 / (X : ℝ) ^ ((1 : ℝ) / 25)) = 6 * ((X : ℝ) / (X : ℝ) ^ ((1 : ℝ) / 25)) by ring, hdiv]
    linarith
  calc (∑ n ∈ Sbad, wPair R W h i j lam n)
      ≤ ∑ _n ∈ Sbad, ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 := Finset.sum_le_sum fun n _ => hw_bd n
    _ = (Sbad.card : ℝ) * (((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (10 * (X : ℝ) ^ ((24 : ℝ) / 25)) * (((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2) :=
        mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = 10 * (X : ℝ) ^ ((24 : ℝ) / 25) * ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 := by ring

/-! ### Unified `k`-dimensional geometric-box upper bound for `r = k + 1` prime products (`k = 3, 4`) -/

set_option maxHeartbeats 1200000 in
/-- Unified upper bound on prime-tuple loss sums for `k ∈ {3, 4}` (`r = k + 1` prime factors). -/
lemma T_loss_rect_upper :
    ∃ C_p : ℝ, 1 ≤ C_p ∧
    ∀ {K R zStar Wbad W' R0 D X v0 k : ℕ} {h : Fin K → ℕ} {i j : Fin K}
      (hij : i ≠ j) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (hWb : 1 ≤ Wbad) (hR : 1 ≤ R)
      (hW1 : 1 ≤ W') (hW2 : 2 ∣ W') (hW3 : 3 ∣ W') (hW'_dvd : W' ∣ Wz zStar Wbad)
      (hR0 : 2 ≤ R0) (hD : 4 ≤ D)
      (hW_lo : ∀ p : ℕ, p.Prime → p ≤ D → p ∣ W')
      (hlog_small : Real.log (R0 : ℝ) / ((D : ℝ) * Real.log (D : ℝ)) ≤ 1 / 2)
      (hz : 10 ^ 10 * (K * K + 1) ≤ zStar)
      (hzR : (10 ^ 9 : ℝ) * Real.log (R : ℝ) ≤ (zStar : ℝ))
      (hPq_R0 : 100 * (K + 1) * (Nat.log 2 (R0 ^ 2) + 1) ≤ zStar)
      (hv0_copj : Nat.Coprime (v0 + h j) W')
      (hdiff : ∀ u v : Fin K, u ≠ v → ∀ p : ℕ, p.Prime → p ∣ Int.natAbs ((h u : ℤ) - (h v : ℤ)) → p ∣ W')
      (y : (Fin K → ℕ) → ℝ)
      (hy_supp : ∀ u, u ∉ TZPS.TupleBox K R (Wz zStar Wbad) → y u = 0)
      (hy_nn : ∀ u, 0 ≤ y u)
      (hy_dec : ∀ u c : Fin K → ℕ, (∀ ℓ, 1 ≤ c ℓ) → y (fun ℓ => u ℓ * c ℓ) ≤ y u)
      {B : ℝ} (hB_nn : 0 ≤ B)
      (hB : ∀ d ∈ TZPS.TupleBox K R (Wz zStar Wbad), |TZPS.lambdaOfY K R (Wz zStar Wbad) y d| ≤ B)
      (hX : 10 ^ 6 ≤ X) (hhj : (h j : ℝ) ≤ (X : ℝ) / 1000) (hR0_lt_X : R0 < X)
      (A_b B_b : Fin k → ℕ) (hA_ge : ∀ t, 1000 ≤ A_b t) (hAB : ∀ t, A_b t ≤ B_b t)
      (hB_le_X : ∀ t, B_b t ≤ X) (hBprod_le : ((∏ t : Fin k, B_b t : ℕ) : ℝ) ≤ (X : ℝ) ^ ((85 : ℝ) / 100))
      (A_last : ℕ) (hAlast_ge : 1000 ≤ A_last)
      (hX_min : ∀ t, (X : ℝ) ^ ((1 : ℝ) / 25) ≤ (A_b t : ℝ) + 1)
      (hAlast_min : (X : ℝ) ^ ((1 : ℝ) / 25) ≤ (A_last : ℝ) + 1)
      (hlog_small_last : (Real.log (3 * (X : ℝ))) ^ 2 ≤ (X : ℝ) ^ ((15 : ℝ) / 200) / 4000)
      (hQpair_nn : 0 ≤ Q2Gen R (Wz zStar Wbad) ({i, j} : Finset (Fin K)) 1 (TZPS.lambdaOfY K R (Wz zStar Wbad) y)),
      let W := Wz zStar Wbad
      let lam := TZPS.lambdaOfY K R W y
      let FullBox := Fintype.piFinset (Fin.snoc (α := fun _ => Finset ℕ) (fun t : Fin k => (Finset.Ioc (A_b t) (B_b t)).filter Nat.Prime)
        ((Finset.Ioc A_last (3 * X)).filter Nat.Prime))
      (∑ n ∈ ((Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W')).filter (fun n => (n + h i).Prime),
          wPair R W h i j lam n * ((FullBox.filter (fun q => ∏ t : Fin (k + 1), q t = n + h j)).card : ℝ)) ≤
        ((106 / 100 : ℝ) * ((1012 / 1000 : ℝ) ^ k) * ((X : ℝ) / ((W'.totient : ℝ) * H2 W' R0 * Real.log (A_last : ℝ))) *
          Q2Gen R W ({i, j} : Finset (Fin K)) 1 lam *
          ∏ t : Fin k, ∑ p ∈ (Finset.Ioc (A_b t) (B_b t)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) +
        (102 * Real.log (X : ℝ) + 2) ^ k *
          (((3 * (X : ℝ)) / (W'.totient : ℝ)) *
            (663552 * ((K * K + 1 : ℕ) : ℝ) * ((Nat.log 2 (R0 ^ 2) + 1 : ℕ) : ℝ) * (Real.log (R0 : ℝ) + 1) ^ 7 / (zStar : ℝ)) *
            D2_pair R W i j y +
          (648 * (Real.log (R0 : ℝ) + 1) ^ 7 / (W'.totient : ℝ)) *
            ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 *
            ((Nat.log 2 (W' * R0 ^ 2 * R ^ 2) + 1 : ℕ) : ℝ) *
            (((k + 1 : ℕ) : ℝ) * (3 * (X : ℝ) ^ ((24 : ℝ) / 25))) +
          81 * (R0 : ℝ) ^ 2 * (Real.log (R0 : ℝ) + 1) ^ 4 * ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 *
            (C_p ^ (k + 1) * Real.sqrt (3 * (X : ℝ)) *
              (Real.log (2 * ((W' * R0 ^ 2 * R ^ 2 : ℕ) : ℝ) * (3 * (X : ℝ)))) ^ (2 * (k + 1)))) := by
  obtain ⟨C_p, hC_p, hbox_grh⟩ := sum_selberg_wPair_prime_box_upper
  refine ⟨C_p, hC_p, ?_⟩
  intro K R zStar Wbad W' R0 D X v0 k h i j hij hk1 hk4 hWb hR hW1 hW2 hW3 hW'_dvd hR0 hD hW_lo hlog_small
    hz hzR hPq_R0 hv0_copj hdiff y hy_supp hy_nn hy_dec B hB_nn hB hX hhj hR0_lt_X A_b B_b hA_ge hAB hB_le_X
    hBprod_le A_last hAlast_ge hX_min hAlast_min hlog_small_last hQpair_nn
  dsimp only
  set W := Wz zStar Wbad
  set lam := TZPS.lambdaOfY K R W y
  set Qpair := Q2Gen R W ({i, j} : Finset (Fin K)) 1 lam
  set FullBox := Fintype.piFinset (Fin.snoc (α := fun _ => Finset ℕ) (fun t : Fin k => (Finset.Ioc (A_b t) (B_b t)).filter Nat.Prime)
    ((Finset.Ioc A_last (3 * X)).filter Nat.Prime))
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hXgt1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hlogAlast_pos : 0 < Real.log (A_last : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < A_last by omega))
  -- Build geometric box product `Boxes = ∏_{t : Fin k} geomIntervals (A_b t) (B_b t)`
  set Boxes : Finset (Fin k → ℕ × ℕ) := Fintype.piFinset (fun t : Fin k => geomIntervals (A_b t) (B_b t))
  let U_box : (Fin k → ℕ × ℕ) → Fin (k + 1) → ℕ := fun iv =>
    Fin.snoc (fun t : Fin k => (iv t).1) (max A_last (Nat.floor ((X : ℝ) / ((∏ t : Fin k, (iv t).2 : ℕ) : ℝ)) - 1))
  let V_box : (Fin k → ℕ × ℕ) → Fin (k + 1) → ℕ := fun iv =>
    Fin.snoc (fun t : Fin k => (iv t).2) (Nat.floor (((2001 : ℝ) / 1000) * (X : ℝ) / ((∏ t : Fin k, (iv t).1 : ℕ) : ℝ)))
  set ActiveBoxes := Boxes.filter (fun iv => U_box iv (Fin.last k) < V_box iv (Fin.last k))
  let PBox_iv : (Fin k → ℕ × ℕ) → Finset (Fin (k + 1) → ℕ) := fun iv =>
    Fintype.piFinset (fun t : Fin (k + 1) => (Finset.Ioc (U_box iv t) (V_box iv t)).filter Nat.Prime)
  -- Step 1: Replace `1_{(n+h i).Prime}` by `selbergSq W' R0 (n + h i)` and lift from `n` to `∑_{iv ∈ ActiveBoxes} ∑_{q ∈ PBox_iv iv}`
  have hstep1 : (∑ n ∈ ((Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W')).filter (fun n => (n + h i).Prime),
        wPair R W h i j lam n * ((FullBox.filter (fun q => ∏ t : Fin (k + 1), q t = n + h j)).card : ℝ)) ≤
      ∑ iv ∈ ActiveBoxes, ∑ q ∈ (PBox_iv iv).filter (fun q => (∏ t : Fin (k + 1), q t) % W' = (v0 + h j) % W'),
        selbergSq W' R0 ((∏ t : Fin (k + 1), q t) - h j + h i) * wPair R W h i j lam ((∏ t : Fin (k + 1), q t) - h j) := by
    have h1 : (∑ n ∈ ((Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W')).filter (fun n => (n + h i).Prime),
          wPair R W h i j lam n * ((FullBox.filter (fun q => ∏ t : Fin (k + 1), q t = n + h j)).card : ℝ)) ≤
        ∑ q ∈ FullBox.filter (fun q => X + h j ≤ ∏ t : Fin (k + 1), q t ∧ ∏ t : Fin (k + 1), q t ≤ 2 * X + h j ∧
            (∏ t : Fin (k + 1), q t) % W' = (v0 + h j) % W'),
          selbergSq W' R0 ((∏ t : Fin (k + 1), q t) - h j + h i) * wPair R W h i j lam ((∏ t : Fin (k + 1), q t) - h j) := by
      have hrew_n : (∑ n ∈ ((Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W')).filter (fun n => (n + h i).Prime),
            wPair R W h i j lam n * ((FullBox.filter (fun q => ∏ t : Fin (k + 1), q t = n + h j)).card : ℝ)) =
          ∑ n ∈ ((Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W')).filter (fun n => (n + h i).Prime),
            ∑ q ∈ FullBox, if ∏ t : Fin (k + 1), q t = n + h j then
              selbergSq W' R0 ((∏ t : Fin (k + 1), q t) - h j + h i) * wPair R W h i j lam ((∏ t : Fin (k + 1), q t) - h j)
            else 0 := by
        refine Finset.sum_congr rfl fun n hn => ?_
        obtain ⟨hn0, hnp⟩ := Finset.mem_filter.mp hn
        have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn0).1
        have hsq1 : selbergSq W' R0 (n + h i) = 1 := selbergSq_eq_one_of_prime hW2 (by omega) hnp (by omega)
        rw [← Finset.sum_filter]
        have hcon : ∀ q ∈ FullBox.filter (fun q => ∏ t : Fin (k + 1), q t = n + h j),
            selbergSq W' R0 ((∏ t : Fin (k + 1), q t) - h j + h i) * wPair R W h i j lam ((∏ t : Fin (k + 1), q t) - h j) =
            wPair R W h i j lam n := fun q hq => by
          rw [(Finset.mem_filter.mp hq).2, Nat.add_sub_cancel, hsq1, one_mul]
        rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hrew_n, Finset.sum_comm]
      set Npr := ((Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W')).filter (fun n => (n + h i).Prime)
      set Qf := FullBox.filter (fun q => X + h j ≤ ∏ t : Fin (k + 1), q t ∧ ∏ t : Fin (k + 1), q t ≤ 2 * X + h j ∧
          (∏ t : Fin (k + 1), q t) % W' = (v0 + h j) % W')
      have hterm_q : ∀ q ∈ FullBox,
          (∑ n ∈ Npr, if ∏ t : Fin (k + 1), q t = n + h j then
            selbergSq W' R0 ((∏ t : Fin (k + 1), q t) - h j + h i) * wPair R W h i j lam ((∏ t : Fin (k + 1), q t) - h j)
          else 0) ≤
          if q ∈ Qf then selbergSq W' R0 ((∏ t : Fin (k + 1), q t) - h j + h i) * wPair R W h i j lam ((∏ t : Fin (k + 1), q t) - h j) else 0 := fun q hq => by
        by_cases hex : ∃ n ∈ Npr, ∏ t : Fin (k + 1), q t = n + h j
        · obtain ⟨n0, hn0, heq0⟩ := hex
          have hqQf : q ∈ Qf := by
            obtain ⟨hn00, _⟩ := Finset.mem_filter.mp hn0
            obtain ⟨hnI, hnW⟩ := Finset.mem_filter.mp hn00
            rcases Finset.mem_Icc.mp hnI with ⟨hl, hr⟩
            exact Finset.mem_filter.mpr ⟨hq, by omega, by omega, by rw [heq0, Nat.add_mod, hnW, ← Nat.add_mod]⟩
          rw [if_pos hqQf, Finset.sum_eq_single n0]
          · simp [heq0]
          · intro n _ hne; split_ifs with h'; omega; rfl
          · intro hnot; exact absurd hn0 hnot
        · push Not at hex
          have h0 : (∑ n ∈ Npr, if ∏ t : Fin (k + 1), q t = n + h j then
              selbergSq W' R0 ((∏ t : Fin (k + 1), q t) - h j + h i) * wPair R W h i j lam ((∏ t : Fin (k + 1), q t) - h j)
            else 0) = 0 := Finset.sum_eq_zero fun n hn => by rw [if_neg (hex n hn)]
          rw [h0]; split_ifs; exact mul_nonneg (selbergSq_nonneg _ _ _) (wPair_nonneg h i j lam _); exact le_rfl
      have hfilt : FullBox.filter (fun q => q ∈ Qf) = Qf := by
        ext q; simp only [Finset.mem_filter, Qf]; tauto
      exact (Finset.sum_le_sum hterm_q).trans_eq (by rw [← Finset.sum_filter, hfilt])
    -- Cover `Qf` by `⋃_{iv ∈ ActiveBoxes} (PBox_iv iv).filter (mod W')`
    set Qf := FullBox.filter (fun q => X + h j ≤ ∏ t : Fin (k + 1), q t ∧ ∏ t : Fin (k + 1), q t ≤ 2 * X + h j ∧
        (∏ t : Fin (k + 1), q t) % W' = (v0 + h j) % W')
    have hcov_q : ∀ q ∈ Qf, ∃ iv ∈ ActiveBoxes, q ∈ (PBox_iv iv).filter (fun q => (∏ t : Fin (k + 1), q t) % W' = (v0 + h j) % W') := fun q hq => by
      obtain ⟨hqF, hlo, hhi, hmod⟩ := Finset.mem_filter.mp hq
      have hqt := Fintype.mem_piFinset.mp hqF
      have hex_iv : ∀ t : Fin k, ∃ iv ∈ geomIntervals (A_b t) (B_b t), q t.castSucc ∈ Finset.Ioc iv.1 iv.2 := fun t => by
        have hmem := hqt t.castSucc
        simp only [Fin.snoc_castSucc] at hmem
        have hI := (Finset.mem_filter.mp hmem).1
        have hsum1 := (geomIntervals_spec (hA_ge t) (hAB t)).2.2 (fun p => if p = q t.castSucc then (1 : ℝ) else 0)
        have hrhs : (∑ p ∈ Finset.Ioc (A_b t) (B_b t), if p = q t.castSucc then (1 : ℝ) else 0) = 1 := by
          rw [Finset.sum_ite_eq', if_pos hI]
        rw [hrhs] at hsum1
        by_contra hnone; push Not at hnone
        have h0 : (∑ iv ∈ geomIntervals (A_b t) (B_b t), ∑ p ∈ Finset.Ioc iv.1 iv.2, if p = q t.castSucc then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun iv hiv => Finset.sum_eq_zero fun p hp =>
            if_neg (fun (heq : p = q t.castSucc) => hnone iv hiv (heq ▸ hp))
        linarith
      choose iv hiv_mem hiv_in using hex_iv
      have hivB : iv ∈ Boxes := Fintype.mem_piFinset.mpr hiv_mem
      have hprod_split : ∏ t : Fin (k + 1), q t = (∏ t : Fin k, q t.castSucc) * q (Fin.last k) := Fin.prod_univ_castSucc q
      have hprod_lo : (∏ t : Fin k, (iv t).1) < ∏ t : Fin k, q t.castSucc := by
        have hle : ∀ t : Fin k, (iv t).1 < q t.castSucc := fun t => (Finset.mem_Ioc.mp (hiv_in t)).1
        have h0 : Fin k := ⟨0, by omega⟩
        rw [← Finset.mul_prod_erase Finset.univ (fun t : Fin k => (iv t).1) (Finset.mem_univ h0),
            ← Finset.mul_prod_erase Finset.univ (fun t : Fin k => q t.castSucc) (Finset.mem_univ h0)]
        have hp_pos : 0 < ∏ t ∈ Finset.univ.erase h0, (iv t).1 :=
          Finset.prod_pos fun t _ => by have := (geomIntervals_spec (hA_ge t) (hAB t)).2.1 (iv t) (hiv_mem t); have := hA_ge t; omega
        exact Nat.mul_lt_mul_of_lt_of_le' (hle h0) (Finset.prod_le_prod fun t _ => (hle t).le) hp_pos
      have hprod_hi : (∏ t : Fin k, q t.castSucc) ≤ ∏ t : Fin k, (iv t).2 :=
        Finset.prod_le_prod fun t _ => (Finset.mem_Ioc.mp (hiv_in t)).2
      have hqlast_mem := hqt (Fin.last k)
      simp only [Fin.snoc_last] at hqlast_mem
      obtain ⟨hqlast_I, hqlast_pr⟩ := Finset.mem_filter.mp hqlast_mem
      have hqlast_gtA : A_last < q (Fin.last k) := (Finset.mem_Ioc.mp hqlast_I).1
      have hqlast_gtF : Nat.floor ((X : ℝ) / ((∏ t : Fin k, (iv t).2 : ℕ) : ℝ)) - 1 < q (Fin.last k) := by
        have hv_pos : (0 : ℝ) < ((∏ t : Fin k, (iv t).2 : ℕ) : ℝ) := by
          exact_mod_cast Finset.prod_pos fun t _ => by have := (geomIntervals_spec (hA_ge t) (hAB t)).2.1 (iv t) (hiv_mem t); have := hA_ge t; omega
        have hgeX : (X : ℝ) ≤ ((∏ t : Fin k, (iv t).2 : ℕ) : ℝ) * (q (Fin.last k) : ℝ) := by
          have hnat : X ≤ (∏ t : Fin k, (iv t).2) * q (Fin.last k) := by
            calc X ≤ X + h j := Nat.le_add_right X (h j)
              _ ≤ ∏ t : Fin (k + 1), q t := hlo
              _ = (∏ t : Fin k, q t.castSucc) * q (Fin.last k) := hprod_split
              _ ≤ (∏ t : Fin k, (iv t).2) * q (Fin.last k) := Nat.mul_le_mul_right _ hprod_hi
          exact_mod_cast hnat
        have hdiv : (X : ℝ) / ((∏ t : Fin k, (iv t).2 : ℕ) : ℝ) ≤ (q (Fin.last k) : ℝ) :=
          (div_le_iff₀ hv_pos).mpr (by linarith)
        have hfl_le : Nat.floor ((X : ℝ) / ((∏ t : Fin k, (iv t).2 : ℕ) : ℝ)) ≤ q (Fin.last k) :=
          Nat.floor_le_of_le hdiv
        have hqpos := hqlast_pr.pos
        omega
      have hqlast_leV : q (Fin.last k) ≤ V_box iv (Fin.last k) := by
        dsimp only [V_box]; simp only [Fin.snoc_last]
        have hu_pos : (0 : ℝ) < ((∏ t : Fin k, (iv t).1 : ℕ) : ℝ) := by
          exact_mod_cast Finset.prod_pos fun t _ => by have := (geomIntervals_spec (hA_ge t) (hAB t)).2.1 (iv t) (hiv_mem t); have := hA_ge t; omega
        refine Nat.le_floor ((le_div_iff₀ hu_pos).mpr ?_)
        have hnat : (∏ t : Fin k, (iv t).1) * q (Fin.last k) ≤ 2 * X + h j :=
          (Nat.mul_le_mul_right _ hprod_lo.le).trans (hprod_split ▸ hhi)
        have hR1 : ((∏ t : Fin k, (iv t).1 : ℕ) : ℝ) * (q (Fin.last k) : ℝ) ≤ 2 * (X : ℝ) + (h j : ℝ) := by exact_mod_cast hnat
        linarith
      have hqlast_gtU : U_box iv (Fin.last k) < q (Fin.last k) := by
        dsimp only [U_box]; simp only [Fin.snoc_last]; exact max_lt hqlast_gtA hqlast_gtF
      have hiv_act : iv ∈ ActiveBoxes := Finset.mem_filter.mpr ⟨hivB, lt_of_lt_of_le hqlast_gtU hqlast_leV⟩
      refine ⟨iv, hiv_act, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun t => ?_, hmod⟩⟩
      refine Fin.lastCases ?_ (fun t0 => ?_) t
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hqlast_gtU, hqlast_leV⟩, hqlast_pr⟩
      · have hmem := hqt t0.castSucc; simp only [Fin.snoc_castSucc] at hmem
        dsimp only [U_box, V_box]; simp only [Fin.snoc_castSucc]
        exact Finset.mem_filter.mpr ⟨hiv_in t0, (Finset.mem_filter.mp hmem).2⟩
    refine h1.trans ?_
    have hbi : Qf ⊆ ActiveBoxes.biUnion (fun iv => (PBox_iv iv).filter (fun q => (∏ t : Fin (k + 1), q t) % W' = (v0 + h j) % W')) :=
      fun q hq => by obtain ⟨iv, hiv, hqin⟩ := hcov_q q hq; exact Finset.mem_biUnion.mpr ⟨iv, hiv, hqin⟩
    have hle1 := Finset.sum_le_sum_of_subset_of_nonneg hbi
      (f := fun q => selbergSq W' R0 ((∏ t : Fin (k + 1), q t) - h j + h i) * wPair R W h i j lam ((∏ t : Fin (k + 1), q t) - h j))
      fun _ _ _ => mul_nonneg (selbergSq_nonneg _ _ _) (wPair_nonneg h i j lam _)
    have hbi_le : (∑ q ∈ ActiveBoxes.biUnion (fun iv => (PBox_iv iv).filter (fun q => (∏ t : Fin (k + 1), q t) % W' = (v0 + h j) % W')),
          selbergSq W' R0 ((∏ t : Fin (k + 1), q t) - h j + h i) * wPair R W h i j lam ((∏ t : Fin (k + 1), q t) - h j)) ≤
        ∑ iv ∈ ActiveBoxes, ∑ q ∈ (PBox_iv iv).filter (fun q => (∏ t : Fin (k + 1), q t) % W' = (v0 + h j) % W'),
          selbergSq W' R0 ((∏ t : Fin (k + 1), q t) - h j + h i) * wPair R W h i j lam ((∏ t : Fin (k + 1), q t) - h j) := by
      let g : (Fin (k + 1) → ℕ) → ℝ := fun q =>
        selbergSq W' R0 ((∏ t : Fin (k + 1), q t) - h j + h i) * wPair R W h i j lam ((∏ t : Fin (k + 1), q t) - h j)
      have hg_nn : ∀ q, 0 ≤ g q := fun q => mul_nonneg (selbergSq_nonneg _ _ _) (wPair_nonneg h i j lam _)
      change (∑ q ∈ ActiveBoxes.biUnion _, g q) ≤ ∑ iv ∈ ActiveBoxes, ∑ q ∈ _, g q
      refine Finset.induction_on ActiveBoxes (by simp) fun a s ha ih => ?_
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hu := Finset.sum_union_inter (s₁ := (PBox_iv a).filter (fun q => (∏ t : Fin (k + 1), q t) % W' = (v0 + h j) % W'))
        (s₂ := s.biUnion (fun iv => (PBox_iv iv).filter (fun q => (∏ t : Fin (k + 1), q t) % W' = (v0 + h j) % W'))) (f := g)
      have hnn_inter : 0 ≤ ∑ q ∈ ((PBox_iv a).filter (fun q => (∏ t : Fin (k + 1), q t) % W' = (v0 + h j) % W')) ∩
          (s.biUnion (fun iv => (PBox_iv iv).filter (fun q => (∏ t : Fin (k + 1), q t) % W' = (v0 + h j) % W'))), g q :=
        Finset.sum_nonneg fun q _ => hg_nn q
      linarith
    exact hle1.trans hbi_le
  -- Step 2: Apply `hbox_grh` to each `iv ∈ ActiveBoxes` and bound `π(u_last, V_last)` via `prime_count_Ioc_bounds`
  set ErrBox : ℝ := ((3 * (X : ℝ)) / (W'.totient : ℝ)) *
      (663552 * ((K * K + 1 : ℕ) : ℝ) * ((Nat.log 2 (R0 ^ 2) + 1 : ℕ) : ℝ) * (Real.log (R0 : ℝ) + 1) ^ 7 / (zStar : ℝ)) *
      D2_pair R W i j y +
    (648 * (Real.log (R0 : ℝ) + 1) ^ 7 / (W'.totient : ℝ)) *
      ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 *
      ((Nat.log 2 (W' * R0 ^ 2 * R ^ 2) + 1 : ℕ) : ℝ) *
      (((k + 1 : ℕ) : ℝ) * (3 * (X : ℝ) ^ ((24 : ℝ) / 25))) +
    81 * (R0 : ℝ) ^ 2 * (Real.log (R0 : ℝ) + 1) ^ 4 * ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 *
      (C_p ^ (k + 1) * Real.sqrt (3 * (X : ℝ)) *
        (Real.log (2 * ((W' * R0 ^ 2 * R ^ 2 : ℕ) : ℝ) * (3 * (X : ℝ)))) ^ (2 * (k + 1)))
  have hlog_big_nn : 0 ≤ Real.log (2 * ((W' * R0 ^ 2 * R ^ 2 : ℕ) : ℝ) * (3 * (X : ℝ))) := by
    have h1 : (1 : ℝ) ≤ ((W' * R0 ^ 2 * R ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.mul_pos hW1 (pow_pos (by omega : 0 < R0) 2)) (pow_pos hR 2)
    exact Real.log_nonneg (by nlinarith)
  have hD2_nn : 0 ≤ D2_pair R W i j y := by
    rw [← D2Gen_pair hij]; exact Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
  have hErrBox_nn : 0 ≤ ErrBox := by
    dsimp only [ErrBox]
    exact add_nonneg (add_nonneg (by positivity) (by positivity))
      (mul_nonneg (by positivity) (mul_nonneg (by positivity) (pow_nonneg hlog_big_nn (2 * (k + 1)))))
  have hper_iv : ∀ iv ∈ ActiveBoxes,
      (∑ q ∈ (PBox_iv iv).filter (fun q => (∏ t : Fin (k + 1), q t) % W' = (v0 + h j) % W'),
        selbergSq W' R0 ((∏ t : Fin (k + 1), q t) - h j + h i) * wPair R W h i j lam ((∏ t : Fin (k + 1), q t) - h j)) ≤
      ((106 / 100 : ℝ) * ((1012 / 1000 : ℝ) ^ k) * ((X : ℝ) / ((W'.totient : ℝ) * H2 W' R0 * Real.log (A_last : ℝ))) * Qpair *
        ∏ t : Fin k, ∑ p ∈ (Finset.Ioc (iv t).1 (iv t).2).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) + ErrBox := fun iv hiv => by
    obtain ⟨hivB, hlt_last⟩ := Finset.mem_filter.mp hiv
    have hiv_sp : ∀ t : Fin k, A_b t ≤ (iv t).1 ∧ (iv t).1 < (iv t).2 ∧ (iv t).2 ≤ B_b t ∧
        ((iv t).2 : ℝ) ≤ (1012 / 1000 : ℝ) * ((iv t).1 : ℝ) := fun t =>
      (geomIntervals_spec (hA_ge t) (hAB t)).2.1 (iv t) (Fintype.mem_piFinset.mp hivB t)
    set U := U_box iv; set V := V_box iv
    have hU2 : ∀ t : Fin (k + 1), 2 ≤ U t := fun t => Fin.lastCases
      (by dsimp only [U, U_box]; simp only [Fin.snoc_last]; exact le_trans (by omega : 2 ≤ A_last) (le_max_left _ _))
      (fun t0 => by dsimp only [U, U_box]; simp only [Fin.snoc_castSucc]; have := (hiv_sp t0).1; have := hA_ge t0; omega) t
    have hUV : ∀ t : Fin (k + 1), U t ≤ V t := fun t => Fin.lastCases hlt_last.le
      (fun t0 => by dsimp only [U, V, U_box, V_box]; simp only [Fin.snoc_castSucc]; exact (hiv_sp t0).2.1.le) t
    have hprod_u_pos : (0 : ℝ) < ((∏ t : Fin k, (iv t).1 : ℕ) : ℝ) := by
      exact_mod_cast Finset.prod_pos fun t _ => by have := (hiv_sp t).1; have := hA_ge t; omega
    have hprod_v_pos : (0 : ℝ) < ((∏ t : Fin k, (iv t).2 : ℕ) : ℝ) := by
      exact_mod_cast Finset.prod_pos fun t _ => by have := (hiv_sp t).1; have := (hiv_sp t).2.1; have := hA_ge t; omega
    have hprod_v_le_u : ((∏ t : Fin k, (iv t).2 : ℕ) : ℝ) ≤ (1012 / 1000 : ℝ) ^ k * ((∏ t : Fin k, (iv t).1 : ℕ) : ℝ) := by
      rw [Nat.cast_prod, Nat.cast_prod]
      calc (∏ t : Fin k, ((iv t).2 : ℝ)) ≤ ∏ t : Fin k, ((1012 / 1000 : ℝ) * ((iv t).1 : ℝ)) :=
            TZPS.prod_le_prod_nonneg (fun _ _ => Nat.cast_nonneg _) fun t _ => (hiv_sp t).2.2.2
        _ = (1012 / 1000 : ℝ) ^ k * ∏ t : Fin k, ((iv t).1 : ℝ) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h1012k : (1012 / 1000 : ℝ) ^ k ≤ (1012 / 1000 : ℝ) ^ (4 : ℕ) :=
      pow_le_pow_right₀ (by norm_num) hk4
    have hVprod_le : ((∏ t : Fin (k + 1), V t : ℕ) : ℝ) ≤ 3 * (X : ℝ) := by
      rw [Fin.prod_univ_castSucc, Nat.cast_mul]
      have hVc : (∏ t : Fin k, V t.castSucc) = ∏ t : Fin k, (iv t).2 :=
        Finset.prod_congr rfl fun t _ => by dsimp only [V, V_box]; simp
      have hVl : (V (Fin.last k) : ℝ) ≤ ((2001 : ℝ) / 1000) * (X : ℝ) / ((∏ t : Fin k, (iv t).1 : ℕ) : ℝ) := by
        dsimp only [V, V_box]; simp only [Fin.snoc_last]; exact Nat.floor_le (by positivity)
      rw [hVc]
      calc ((∏ t : Fin k, (iv t).2 : ℕ) : ℝ) * (V (Fin.last k) : ℝ)
          ≤ ((1012 / 1000 : ℝ) ^ k * ((∏ t : Fin k, (iv t).1 : ℕ) : ℝ)) * (((2001 : ℝ) / 1000) * (X : ℝ) / ((∏ t : Fin k, (iv t).1 : ℕ) : ℝ)) :=
            mul_le_mul hprod_v_le_u hVl (Nat.cast_nonneg _) (by positivity)
        _ = (1012 / 1000 : ℝ) ^ k * ((2001 : ℝ) / 1000) * (X : ℝ) := by field_simp [hprod_u_pos.ne']
        _ ≤ (1012 / 1000 : ℝ) ^ (4 : ℕ) * ((2001 : ℝ) / 1000) * (X : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1012k (by norm_num)) hXpos.le
        _ ≤ 3 * (X : ℝ) := by nlinarith
    have hVprod_nat : (∏ t : Fin (k + 1), V t) ≤ 3 * X := by exact_mod_cast hVprod_le
    have hU_hj : h j ≤ ∏ t : Fin (k + 1), U t := by
      rw [Fin.prod_univ_castSucc]
      have hUc : (∏ t : Fin k, U t.castSucc) = ∏ t : Fin k, (iv t).1 :=
        Finset.prod_congr rfl fun t _ => by dsimp only [U, U_box]; simp
      rw [hUc]
      have hUl : (X : ℝ) / ((∏ t : Fin k, (iv t).2 : ℕ) : ℝ) - 2 ≤ (U (Fin.last k) : ℝ) := by
        dsimp only [U, U_box]; simp only [Fin.snoc_last]
        have hm : (Nat.floor ((X : ℝ) / ((∏ t : Fin k, (iv t).2 : ℕ) : ℝ)) - 1 : ℕ) ≤
            max A_last (Nat.floor ((X : ℝ) / ((∏ t : Fin k, (iv t).2 : ℕ) : ℝ)) - 1) := le_max_right _ _
        have hfl := Nat.sub_one_lt_floor ((X : ℝ) / ((∏ t : Fin k, (iv t).2 : ℕ) : ℝ))
        have hcast : ((Nat.floor ((X : ℝ) / ((∏ t : Fin k, (iv t).2 : ℕ) : ℝ)) : ℕ) : ℝ) - 1 ≤
            ((Nat.floor ((X : ℝ) / ((∏ t : Fin k, (iv t).2 : ℕ) : ℝ)) - 1 : ℕ) : ℝ) := by
          cases Nat.floor ((X : ℝ) / ((∏ t : Fin k, (iv t).2 : ℕ) : ℝ)) with
          | zero => simp
          | succ n => push_cast; linarith
        exact le_trans (by linarith : (X : ℝ) / ((∏ t : Fin k, (iv t).2 : ℕ) : ℝ) - 2 ≤
          ((Nat.floor ((X : ℝ) / ((∏ t : Fin k, (iv t).2 : ℕ) : ℝ)) - 1 : ℕ) : ℝ)) (by exact_mod_cast hm)
      have hprod_v_leB : ((∏ t : Fin k, (iv t).2 : ℕ) : ℝ) ≤ (X : ℝ) ^ ((85 : ℝ) / 100) :=
        (by exact_mod_cast Finset.prod_le_prod fun t _ => (hiv_sp t).2.2.1 : ((∏ t : Fin k, (iv t).2 : ℕ) : ℝ) ≤ ((∏ t : Fin k, B_b t : ℕ) : ℝ)).trans hBprod_le
      have hprod_u_leB : ((∏ t : Fin k, (iv t).1 : ℕ) : ℝ) ≤ (X : ℝ) ^ ((85 : ℝ) / 100) :=
        (by exact_mod_cast Finset.prod_le_prod fun t _ => (hiv_sp t).2.1.le : ((∏ t : Fin k, (iv t).1 : ℕ) : ℝ) ≤ ((∏ t : Fin k, (iv t).2 : ℕ) : ℝ)).trans hprod_v_leB
      have hprod_ge : (X : ℝ) / 4 ≤ ((∏ t : Fin k, (iv t).1 : ℕ) : ℝ) * (U (Fin.last k) : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hUl hprod_u_pos.le
        have hratio : (1 / (1012 / 1000 : ℝ) ^ (4 : ℕ)) * (X : ℝ) ≤
            ((∏ t : Fin k, (iv t).1 : ℕ) : ℝ) * ((X : ℝ) / ((∏ t : Fin k, (iv t).2 : ℕ) : ℝ)) := by
          have hdiv := div_le_div_of_nonneg_left hXpos.le hprod_v_pos
            (hprod_v_le_u.trans (mul_le_mul_of_nonneg_right h1012k hprod_u_pos.le))
          have hmul := mul_le_mul_of_nonneg_left hdiv hprod_u_pos.le
          refine le_trans ?_ hmul
          have hne : (1012 / 1000 : ℝ) ^ (4 : ℕ) ≠ 0 := by norm_num
          exact le_of_eq (by field_simp [hprod_u_pos.ne', hne])
        have hX85 : 2 * (X : ℝ) ^ ((85 : ℝ) / 100) ≤ (X : ℝ) / 2 := by
          have h15 : (4 : ℝ) ≤ (X : ℝ) ^ ((15 : ℝ) / 100) := by
            have h6 : (10 ^ 6 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
            have hpow : (4 : ℝ) ≤ (10 ^ 6 : ℝ) ^ ((15 : ℝ) / 100) := by
              have h4 : (4 : ℝ) ^ (20 : ℕ) ≤ (10 ^ 6 : ℝ) ^ (3 : ℕ) := by norm_num
              have h20 : (0 : ℝ) ≤ 4 := by norm_num
              calc (4 : ℝ) = ((4 : ℝ) ^ (20 : ℕ)) ^ ((1 : ℝ) / 20) := by rw [← Real.rpow_natCast, ← Real.rpow_mul h20]; norm_num
                _ ≤ ((10 ^ 6 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 20) := Real.rpow_le_rpow (by positivity) h4 (by norm_num)
                _ = (10 ^ 6 : ℝ) ^ ((15 : ℝ) / 100) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
            exact hpow.trans (Real.rpow_le_rpow (by positivity) h6 (by norm_num))
          have hmul := mul_le_mul_of_nonneg_right h15 (Real.rpow_nonneg hXpos.le ((85 : ℝ) / 100))
          rw [← Real.rpow_add hXpos, show (15 : ℝ) / 100 + 85 / 100 = 1 by norm_num, Real.rpow_one] at hmul
          linarith
        have h1012_4 : (3 / 4 : ℝ) ≤ 1 / (1012 / 1000 : ℝ) ^ (4 : ℕ) := by norm_num
        have h34 := mul_le_mul_of_nonneg_right h1012_4 hXpos.le
        linarith [show ((∏ t : Fin k, (iv t).1 : ℕ) : ℝ) * ((X : ℝ) / ((∏ t : Fin k, (iv t).2 : ℕ) : ℝ) - 2) =
          ((∏ t : Fin k, (iv t).1 : ℕ) : ℝ) * ((X : ℝ) / ((∏ t : Fin k, (iv t).2 : ℕ) : ℝ)) - 2 * ((∏ t : Fin k, (iv t).1 : ℕ) : ℝ) by ring]
      have hhj_le : (h j : ℝ) ≤ ((∏ t : Fin k, (iv t).1 : ℕ) : ℝ) * (U (Fin.last k) : ℝ) := by linarith
      exact_mod_cast hhj_le
    -- Apply `hbox_grh`
    have hgrh_iv := hbox_grh hij (Nat.succ_pos k) hWb hR hW1 hW2 hW3 hW'_dvd hR0 hD hW_lo hlog_small hz hzR hPq_R0
      hv0_copj hdiff y hy_supp hy_nn hy_dec hB_nn hB U V hU2 hUV hU_hj hVprod_nat (by omega)
    dsimp only at hgrh_iv
    -- Bound the main term via `prime_count_Ioc_bounds` on `Fin.last k` and `1/U_t ≤ 1.012/p` on `t < k`
    have hmain_iv : ((∏ t : Fin (k + 1), (((Finset.Ioc (U t) (V t)).filter Nat.Prime).card : ℝ)) / ((W'.totient : ℝ) * H2 W' R0)) * Qpair ≤
        (106 / 100 : ℝ) * ((1012 / 1000 : ℝ) ^ k) * ((X : ℝ) / ((W'.totient : ℝ) * H2 W' R0 * Real.log (A_last : ℝ))) * Qpair *
          ∏ t : Fin k, ∑ p ∈ (Finset.Ioc (iv t).1 (iv t).2).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
      have hUl_ge : A_last ≤ U (Fin.last k) := by dsimp only [U, U_box]; simp only [Fin.snoc_last]; exact le_max_left _ _
      have hpi_last := (prime_count_Ioc_bounds (U := U (Fin.last k)) (V := V (Fin.last k)) (by omega) hlt_last.le).2
      have hVl_le_3X : (V (Fin.last k) : ℝ) ≤ 3 * (X : ℝ) := by
        have h1 : V (Fin.last k) ≤ ∏ t : Fin (k + 1), V t := by
          rw [Fin.prod_univ_castSucc]
          exact Nat.le_mul_of_pos_left _ (Finset.prod_pos fun t _ => by have := hU2 t.castSucc; have := hUV t.castSucc; omega)
        exact (by exact_mod_cast h1 : (V (Fin.last k) : ℝ) ≤ ((∏ t : Fin (k + 1), V t : ℕ) : ℝ)).trans hVprod_le
      have hdiff_last : (V (Fin.last k) : ℝ) - (U (Fin.last k) : ℝ) +
            Real.sqrt (V (Fin.last k) : ℝ) * (Real.log (V (Fin.last k) : ℝ)) ^ 2 ≤
          (106 / 100 : ℝ) * ((X : ℝ) / ((∏ t : Fin k, (iv t).1 : ℕ) : ℝ)) := by
        have hVl_hi : (V (Fin.last k) : ℝ) ≤ ((2001 : ℝ) / 1000) * ((X : ℝ) / ((∏ t : Fin k, (iv t).1 : ℕ) : ℝ)) := by
          dsimp only [V, V_box]; simp only [Fin.snoc_last]
          exact (Nat.floor_le (by positivity)).trans_eq (mul_div_assoc _ _ _)
        have hUl_lo : (X : ℝ) / ((∏ t : Fin k, (iv t).2 : ℕ) : ℝ) - 2 ≤ (U (Fin.last k) : ℝ) := by
          dsimp only [U, U_box]; simp only [Fin.snoc_last]
          have hm : (Nat.floor ((X : ℝ) / ((∏ t : Fin k, (iv t).2 : ℕ) : ℝ)) - 1 : ℕ) ≤
              max A_last (Nat.floor ((X : ℝ) / ((∏ t : Fin k, (iv t).2 : ℕ) : ℝ)) - 1) := le_max_right _ _
          have hfl := Nat.sub_one_lt_floor ((X : ℝ) / ((∏ t : Fin k, (iv t).2 : ℕ) : ℝ))
          have hcast : ((Nat.floor ((X : ℝ) / ((∏ t : Fin k, (iv t).2 : ℕ) : ℝ)) : ℕ) : ℝ) - 1 ≤
              ((Nat.floor ((X : ℝ) / ((∏ t : Fin k, (iv t).2 : ℕ) : ℝ)) - 1 : ℕ) : ℝ) := by
            cases Nat.floor ((X : ℝ) / ((∏ t : Fin k, (iv t).2 : ℕ) : ℝ)) with
            | zero => simp
            | succ n => push_cast; linarith
          exact le_trans (by linarith : (X : ℝ) / ((∏ t : Fin k, (iv t).2 : ℕ) : ℝ) - 2 ≤
            ((Nat.floor ((X : ℝ) / ((∏ t : Fin k, (iv t).2 : ℕ) : ℝ)) - 1 : ℕ) : ℝ)) (by exact_mod_cast hm)
        have hinv_v : (1 / (1012 / 1000 : ℝ) ^ (4 : ℕ)) * ((X : ℝ) / ((∏ t : Fin k, (iv t).1 : ℕ) : ℝ)) ≤
            (X : ℝ) / ((∏ t : Fin k, (iv t).2 : ℕ) : ℝ) := by
          have h1 := div_le_div_of_nonneg_left hXpos.le hprod_v_pos (hprod_v_le_u.trans (mul_le_mul_of_nonneg_right h1012k hprod_u_pos.le))
          refine le_trans ?_ h1
          have hne : (1012 / 1000 : ℝ) ^ (4 : ℕ) ≠ 0 := by norm_num
          exact le_of_eq (by field_simp [hprod_u_pos.ne', hne])
        have hprod_u_le85 : ((∏ t : Fin k, (iv t).1 : ℕ) : ℝ) ≤ (X : ℝ) ^ ((85 : ℝ) / 100) :=
          (by exact_mod_cast Finset.prod_le_prod fun t _ => (hiv_sp t).2.1.le.trans (hiv_sp t).2.2.1 :
            ((∏ t : Fin k, (iv t).1 : ℕ) : ℝ) ≤ ((∏ t : Fin k, B_b t : ℕ) : ℝ)).trans hBprod_le
        have hX_div_u_ge : (X : ℝ) ^ ((15 : ℝ) / 100) ≤ (X : ℝ) / ((∏ t : Fin k, (iv t).1 : ℕ) : ℝ) := by
          have h1 := div_le_div_of_nonneg_left hXpos.le hprod_u_pos hprod_u_le85
          refine le_trans ?_ h1
          exact le_of_eq (by
            calc (X : ℝ) ^ ((15 : ℝ) / 100) = (X : ℝ) ^ ((1 : ℝ) - 85 / 100) := by norm_num
              _ = (X : ℝ) ^ (1 : ℝ) / (X : ℝ) ^ ((85 : ℝ) / 100) := Real.rpow_sub hXpos _ _
              _ = (X : ℝ) / (X : ℝ) ^ ((85 : ℝ) / 100) := by rw [Real.rpow_one])
        set Y : ℝ := (X : ℝ) / ((∏ t : Fin k, (iv t).1 : ℕ) : ℝ)
        have hY_pos : 0 < Y := div_pos hXpos hprod_u_pos
        have hlog3X_ge1 : (1 : ℝ) ≤ (Real.log (3 * (X : ℝ))) ^ 2 := by
          have h3 : (3 : ℝ) ≤ 3 * (X : ℝ) := by linarith
          have hl : (1 : ℝ) ≤ Real.log (3 * (X : ℝ)) := by
            have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
            have h1 := Real.log_le_log (Real.exp_pos 1) (he.trans h3)
            rwa [Real.log_exp] at h1
          nlinarith
        have hX15200_ge : (4000 : ℝ) ≤ (X : ℝ) ^ ((15 : ℝ) / 200) := by linarith
        have hsqrtY_ge : (X : ℝ) ^ ((15 : ℝ) / 200) ≤ Real.sqrt Y := by
          have hsq : ((X : ℝ) ^ ((15 : ℝ) / 200)) ^ 2 = (X : ℝ) ^ ((15 : ℝ) / 100) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
          rw [← Real.sqrt_sq (Real.rpow_nonneg hXpos.le _), hsq]
          exact Real.sqrt_le_sqrt hX_div_u_ge
        have hY_ge4000 : (4000 : ℝ) ≤ Y := by
          have h1 : (X : ℝ) ^ ((15 : ℝ) / 200) ≤ (X : ℝ) ^ ((15 : ℝ) / 100) :=
            Real.rpow_le_rpow_of_exponent_le hXgt1.le (by norm_num)
          linarith
        have h2_small : (2 : ℝ) ≤ (1 / 2000 : ℝ) * Y := by linarith
        have hsqrt_bd : Real.sqrt (V (Fin.last k) : ℝ) * (Real.log (V (Fin.last k) : ℝ)) ^ 2 ≤ (1 / 2000 : ℝ) * Y := by
          have hVl_le3Y : (V (Fin.last k) : ℝ) ≤ 3 * Y := by linarith
          have hsq1 : Real.sqrt (V (Fin.last k) : ℝ) ≤ 2 * Real.sqrt Y := by
            calc Real.sqrt (V (Fin.last k) : ℝ) ≤ Real.sqrt (3 * Y) := Real.sqrt_le_sqrt hVl_le3Y
              _ = Real.sqrt 3 * Real.sqrt Y := Real.sqrt_mul (by norm_num) Y
              _ ≤ 2 * Real.sqrt Y := mul_le_mul_of_nonneg_right (by rw [Real.sqrt_le_left (by norm_num)]; norm_num) (Real.sqrt_nonneg Y)
          have hlog1 : (Real.log (V (Fin.last k) : ℝ)) ^ 2 ≤ (Real.log (3 * (X : ℝ))) ^ 2 := by
            have hVl_ge1 : (1 : ℝ) ≤ (V (Fin.last k) : ℝ) := by exact_mod_cast (show 1 ≤ V (Fin.last k) by have := hU2 (Fin.last k); have := hUV (Fin.last k); omega)
            exact pow_le_pow_left₀ (Real.log_nonneg hVl_ge1) (Real.log_le_log (by linarith) hVl_le_3X) 2
          have hprod1 : Real.sqrt (V (Fin.last k) : ℝ) * (Real.log (V (Fin.last k) : ℝ)) ^ 2 ≤
              (2 * Real.sqrt Y) * ((X : ℝ) ^ ((15 : ℝ) / 200) / 4000) :=
            mul_le_mul hsq1 (hlog1.trans hlog_small_last) (sq_nonneg _) (by positivity)
          have hprod2 : (2 * Real.sqrt Y) * ((X : ℝ) ^ ((15 : ℝ) / 200) / 4000) ≤ (2 * Real.sqrt Y) * (Real.sqrt Y / 4000) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsqrtY_ge (by norm_num)) (by positivity)
          have hsqY : (2 * Real.sqrt Y) * (Real.sqrt Y / 4000) = (1 / 2000 : ℝ) * Y := by
            have h := Real.mul_self_sqrt hY_pos.le
            calc (2 * Real.sqrt Y) * (Real.sqrt Y / 4000) = (1 / 2000 : ℝ) * (Real.sqrt Y * Real.sqrt Y) := by ring
              _ = (1 / 2000 : ℝ) * Y := by rw [h]
          linarith
        have hnum_c : (2001 : ℝ) / 1000 - 1 / (1012 / 1000 : ℝ) ^ (4 : ℕ) + 1 / 2000 + 1 / 2000 ≤ 106 / 100 := by norm_num
        have hm := mul_le_mul_of_nonneg_right hnum_c hY_pos.le
        dsimp only [Y] at h2_small hsqrt_bd hm
        linarith
      have hlogU_ge : Real.log (A_last : ℝ) ≤ Real.log (U (Fin.last k) : ℝ) :=
        Real.log_le_log (by exact_mod_cast (show 0 < A_last by omega)) (by exact_mod_cast hUl_ge)
      have hpi_last_ub : (((Finset.Ioc (U (Fin.last k)) (V (Fin.last k))).filter Nat.Prime).card : ℝ) ≤
          (106 / 100 : ℝ) * ((X : ℝ) / ((∏ t : Fin k, (iv t).1 : ℕ) : ℝ)) / Real.log (A_last : ℝ) :=
        hpi_last.trans (div_le_div₀ (by positivity) hdiff_last hlogAlast_pos hlogU_ge)
      have hpi_init_ub : (∏ t : Fin k, (((Finset.Ioc (U t.castSucc) (V t.castSucc)).filter Nat.Prime).card : ℝ)) /
            ((∏ t : Fin k, (iv t).1 : ℕ) : ℝ) ≤
          (1012 / 1000 : ℝ) ^ k * ∏ t : Fin k, ∑ p ∈ (Finset.Ioc (iv t).1 (iv t).2).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
        rw [Nat.cast_prod, ← Finset.prod_div_distrib]
        calc (∏ t : Fin k, ((((Finset.Ioc (U t.castSucc) (V t.castSucc)).filter Nat.Prime).card : ℝ) / ((iv t).1 : ℝ)))
            ≤ ∏ t : Fin k, ((1012 / 1000 : ℝ) * ∑ p ∈ (Finset.Ioc (iv t).1 (iv t).2).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) := by
              refine TZPS.prod_le_prod_nonneg (fun _ _ => by positivity) fun t _ => ?_
              have hUVeq : Finset.Ioc (U t.castSucc) (V t.castSucc) = Finset.Ioc (iv t).1 (iv t).2 := by
                dsimp only [U, V, U_box, V_box]; simp
              rw [hUVeq, Finset.mul_sum]
              have hcard_sum : ((((Finset.Ioc (iv t).1 (iv t).2).filter Nat.Prime).card : ℝ) / ((iv t).1 : ℝ)) =
                  ∑ _p ∈ (Finset.Ioc (iv t).1 (iv t).2).filter Nat.Prime, (1 : ℝ) / ((iv t).1 : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul]; ring
              rw [hcard_sum]
              refine Finset.sum_le_sum fun p hp => ?_
              have hp_le : (p : ℝ) ≤ ((iv t).2 : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
              have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
              have hu_pos : (0 : ℝ) < ((iv t).1 : ℝ) := by exact_mod_cast (show 0 < (iv t).1 by have := (hiv_sp t).1; have := hA_ge t; omega)
              rw [mul_one_div, div_le_div_iff₀ hu_pos hp_pos, one_mul]
              exact hp_le.trans (hiv_sp t).2.2.2
          _ = (1012 / 1000 : ℝ) ^ k * ∏ t : Fin k, ∑ p ∈ (Finset.Ioc (iv t).1 (iv t).2).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hprod_all : (∏ t : Fin (k + 1), (((Finset.Ioc (U t) (V t)).filter Nat.Prime).card : ℝ)) ≤
          (106 / 100 : ℝ) * ((1012 / 1000 : ℝ) ^ k) * ((X : ℝ) / Real.log (A_last : ℝ)) *
            ∏ t : Fin k, ∑ p ∈ (Finset.Ioc (iv t).1 (iv t).2).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
        rw [Fin.prod_univ_castSucc]
        have h1 := mul_le_mul_of_nonneg_left hpi_last_ub (Finset.prod_nonneg (s := (Finset.univ : Finset (Fin k)))
          fun t _ => Nat.cast_nonneg (((Finset.Ioc (U t.castSucc) (V t.castSucc)).filter Nat.Prime).card))
        have h2 := mul_le_mul_of_nonneg_right hpi_init_ub (by positivity : 0 ≤ (106 / 100 : ℝ) * ((X : ℝ) / Real.log (A_last : ℝ)))
        have hre1 : (∏ t : Fin k, (((Finset.Ioc (U t.castSucc) (V t.castSucc)).filter Nat.Prime).card : ℝ)) *
              ((106 / 100 : ℝ) * ((X : ℝ) / ((∏ t : Fin k, (iv t).1 : ℕ) : ℝ)) / Real.log (A_last : ℝ)) =
            ((∏ t : Fin k, (((Finset.Ioc (U t.castSucc) (V t.castSucc)).filter Nat.Prime).card : ℝ)) / ((∏ t : Fin k, (iv t).1 : ℕ) : ℝ)) *
              ((106 / 100 : ℝ) * ((X : ℝ) / Real.log (A_last : ℝ))) := by ring
        linarith only [h1, h2, hre1,
          show (1012 / 1000 : ℝ) ^ k * (∏ t : Fin k, ∑ p ∈ (Finset.Ioc (iv t).1 (iv t).2).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) *
              ((106 / 100 : ℝ) * ((X : ℝ) / Real.log (A_last : ℝ))) =
            (106 / 100 : ℝ) * (1012 / 1000 : ℝ) ^ k * ((X : ℝ) / Real.log (A_last : ℝ)) *
              ∏ t : Fin k, ∑ p ∈ (Finset.Ioc (iv t).1 (iv t).2).filter Nat.Prime, (1 : ℝ) / (p : ℝ) by ring]
      have hH2_pos : 0 < H2 W' R0 := lt_of_lt_of_le zero_lt_one (H2_ge_one hW2 (by omega))
      have hm := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hprod_all (by positivity : 0 ≤ (W'.totient : ℝ) * H2 W' R0)) hQpair_nn
      refine hm.trans_eq ?_; ring
    -- Bound the 3 error terms of `hgrh_iv` by `ErrBox`
    have herr_iv : ((∏ t : Fin (k + 1), (V t : ℝ)) / (W'.totient : ℝ)) *
          (663552 * ((K * K + 1 : ℕ) : ℝ) * ((Nat.log 2 (R0 ^ 2) + 1 : ℕ) : ℝ) * (Real.log (R0 : ℝ) + 1) ^ 7 / (zStar : ℝ)) *
          D2_pair R W i j y +
        (648 * (Real.log (R0 : ℝ) + 1) ^ 7 / (W'.totient : ℝ)) *
          ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 *
          ((Nat.log 2 (W' * R0 ^ 2 * R ^ 2) + 1 : ℕ) : ℝ) *
          (∑ t : Fin (k + 1), ∏ s ∈ Finset.univ.erase t, (V s : ℝ)) +
        81 * (R0 : ℝ) ^ 2 * (Real.log (R0 : ℝ) + 1) ^ 4 * ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 *
          (C_p ^ (k + 1) * Real.sqrt ((∏ t : Fin (k + 1), V t : ℕ) : ℝ) *
            (Real.log (2 * ((W' * R0 ^ 2 * R ^ 2 : ℕ) : ℝ) * (3 * (X : ℝ)))) ^ (2 * (k + 1))) ≤ ErrBox := by
      dsimp only [ErrBox]
      have hVcast : (∏ t : Fin (k + 1), (V t : ℝ)) ≤ 3 * (X : ℝ) := by rw [← Nat.cast_prod]; exact hVprod_le
      have he1 : ((∏ t : Fin (k + 1), (V t : ℝ)) / (W'.totient : ℝ)) *
            (663552 * ((K * K + 1 : ℕ) : ℝ) * ((Nat.log 2 (R0 ^ 2) + 1 : ℕ) : ℝ) * (Real.log (R0 : ℝ) + 1) ^ 7 / (zStar : ℝ)) *
            D2_pair R W i j y ≤
          ((3 * (X : ℝ)) / (W'.totient : ℝ)) *
            (663552 * ((K * K + 1 : ℕ) : ℝ) * ((Nat.log 2 (R0 ^ 2) + 1 : ℕ) : ℝ) * (Real.log (R0 : ℝ) + 1) ^ 7 / (zStar : ℝ)) *
            D2_pair R W i j y :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hVcast (Nat.cast_nonneg _)) (by positivity)) hD2_nn
      have hsum_erase : (∑ t : Fin (k + 1), ∏ s ∈ Finset.univ.erase t, (V s : ℝ)) ≤
          ((k + 1 : ℕ) : ℝ) * (3 * (X : ℝ) ^ ((24 : ℝ) / 25)) := by
        have hpt : ∀ t : Fin (k + 1), (∏ s ∈ Finset.univ.erase t, (V s : ℝ)) ≤ 3 * (X : ℝ) ^ ((24 : ℝ) / 25) := fun t => by
          have hVt_ge : (X : ℝ) ^ ((1 : ℝ) / 25) ≤ (V t : ℝ) := by
            refine Fin.lastCases ?_ ?_ t
            · have hlt_v : A_last < V (Fin.last k) := lt_of_le_of_lt
                (by dsimp only [U, U_box]; simp only [Fin.snoc_last]; exact le_max_left _ _) hlt_last
              have hle_v : (A_last : ℝ) + 1 ≤ (V (Fin.last k) : ℝ) := by exact_mod_cast hlt_v
              exact hAlast_min.trans hle_v
            · intro t0
              have hlt_v : A_b t0 < V t0.castSucc := lt_of_le_of_lt (hiv_sp t0).1 (by
                dsimp only [V, V_box]; simp only [Fin.snoc_castSucc]; exact (hiv_sp t0).2.1)
              have hle_v : (A_b t0 : ℝ) + 1 ≤ (V t0.castSucc : ℝ) := by exact_mod_cast hlt_v
              exact (hX_min t0).trans hle_v
          have hVt_pos : (0 : ℝ) < (V t : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hXpos _) hVt_ge
          have hmul : (V t : ℝ) * (∏ s ∈ Finset.univ.erase t, (V s : ℝ)) ≤ 3 * (X : ℝ) := by
            rw [Finset.mul_prod_erase Finset.univ (fun s => (V s : ℝ)) (Finset.mem_univ t)]; exact hVcast
          have hdiv : (∏ s ∈ Finset.univ.erase t, (V s : ℝ)) ≤ 3 * (X : ℝ) / (V t : ℝ) :=
            (le_div_iff₀ hVt_pos).mpr (by linarith)
          have hdiv2 : 3 * (X : ℝ) / (V t : ℝ) ≤ 3 * (X : ℝ) / (X : ℝ) ^ ((1 : ℝ) / 25) :=
            div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hXpos _) hVt_ge
          refine (hdiv.trans hdiv2).trans_eq ?_
          rw [mul_div_assoc]; congr 1
          calc (X : ℝ) / (X : ℝ) ^ ((1 : ℝ) / 25) = (X : ℝ) ^ (1 : ℝ) / (X : ℝ) ^ ((1 : ℝ) / 25) := by rw [Real.rpow_one]
            _ = (X : ℝ) ^ ((1 : ℝ) - 1 / 25) := (Real.rpow_sub hXpos _ _).symm
            _ = (X : ℝ) ^ ((24 : ℝ) / 25) := by norm_num
        exact (Finset.sum_le_sum fun t _ => hpt t).trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
      have he2 : (648 * (Real.log (R0 : ℝ) + 1) ^ 7 / (W'.totient : ℝ)) *
            ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 *
            ((Nat.log 2 (W' * R0 ^ 2 * R ^ 2) + 1 : ℕ) : ℝ) *
            (∑ t : Fin (k + 1), ∏ s ∈ Finset.univ.erase t, (V s : ℝ)) ≤
          (648 * (Real.log (R0 : ℝ) + 1) ^ 7 / (W'.totient : ℝ)) *
            ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 *
            ((Nat.log 2 (W' * R0 ^ 2 * R ^ 2) + 1 : ℕ) : ℝ) *
            (((k + 1 : ℕ) : ℝ) * (3 * (X : ℝ) ^ ((24 : ℝ) / 25))) :=
        mul_le_mul_of_nonneg_left hsum_erase (by positivity)
      have he3 : 81 * (R0 : ℝ) ^ 2 * (Real.log (R0 : ℝ) + 1) ^ 4 * ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 *
            (C_p ^ (k + 1) * Real.sqrt ((∏ t : Fin (k + 1), V t : ℕ) : ℝ) *
              (Real.log (2 * ((W' * R0 ^ 2 * R ^ 2 : ℕ) : ℝ) * (3 * (X : ℝ)))) ^ (2 * (k + 1))) ≤
          81 * (R0 : ℝ) ^ 2 * (Real.log (R0 : ℝ) + 1) ^ 4 * ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 *
            (C_p ^ (k + 1) * Real.sqrt (3 * (X : ℝ)) *
              (Real.log (2 * ((W' * R0 ^ 2 * R ^ 2 : ℕ) : ℝ) * (3 * (X : ℝ)))) ^ (2 * (k + 1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hVprod_le) (by positivity))
          (pow_nonneg hlog_big_nn (2 * (k + 1)))) (by positivity)
      linarith
    dsimp only [Nat.succ_eq_add_one] at hgrh_iv
    linarith only [hgrh_iv, hmain_iv, herr_iv]
  -- Step 3: Sum `hper_iv` over `iv ∈ ActiveBoxes ⊆ Boxes`
  have hsum_act := Finset.sum_le_sum hper_iv
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum_act
  have hprod_sum : (∑ iv ∈ ActiveBoxes, ∏ t : Fin k, ∑ p ∈ (Finset.Ioc (iv t).1 (iv t).2).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
      ∏ t : Fin k, ∑ p ∈ (Finset.Ioc (A_b t) (B_b t)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg (show ActiveBoxes ⊆ Boxes from Finset.filter_subset _ Boxes)
      (f := fun iv : Fin k → ℕ × ℕ => ∏ t : Fin k, ∑ p ∈ (Finset.Ioc (iv t).1 (iv t).2).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
      fun _ _ _ => Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    refine hsub.trans_eq ?_
    dsimp only [Boxes]
    rw [← Finset.prod_univ_sum (t := fun t : Fin k => geomIntervals (A_b t) (B_b t))
      (f := fun (_ : Fin k) (iv : ℕ × ℕ) => ∑ p ∈ (Finset.Ioc iv.1 iv.2).filter Nat.Prime, (1 : ℝ) / (p : ℝ))]
    refine Finset.prod_congr rfl fun t _ => ?_
    have h1 := (geomIntervals_spec (hA_ge t) (hAB t)).2.2 (fun p => if p.Prime then (1 : ℝ) / (p : ℝ) else 0)
    simpa only [Finset.sum_filter] using h1
  have hcard_act : (ActiveBoxes.card : ℝ) ≤ (102 * Real.log (X : ℝ) + 2) ^ k := by
    have hle1 : (ActiveBoxes.card : ℝ) ≤ (Boxes.card : ℝ) := by exact_mod_cast Finset.card_le_card (show ActiveBoxes ⊆ Boxes from Finset.filter_subset _ Boxes)
    have hBoxes : (Boxes.card : ℝ) = ∏ t : Fin k, ((geomIntervals (A_b t) (B_b t)).card : ℝ) := by
      dsimp only [Boxes]; rw [Fintype.card_piFinset, Nat.cast_prod]
    have hprod_c : (∏ t : Fin k, ((geomIntervals (A_b t) (B_b t)).card : ℝ)) ≤ (102 * Real.log (X : ℝ) + 2) ^ k := by
      calc (∏ t : Fin k, ((geomIntervals (A_b t) (B_b t)).card : ℝ))
          ≤ ∏ _t : Fin k, (102 * Real.log (X : ℝ) + 2) :=
            TZPS.prod_le_prod_nonneg (fun _ _ => Nat.cast_nonneg _) fun t _ =>
              ((geomIntervals_spec (hA_ge t) (hAB t)).1).trans (by
                have hBpos : (0 : ℝ) < (B_b t : ℝ) := by exact_mod_cast (show 0 < B_b t by have := hA_ge t; have := hAB t; omega)
                have hlog := Real.log_le_log hBpos (by exact_mod_cast hB_le_X t : (B_b t : ℝ) ≤ (X : ℝ))
                linarith)
        _ = (102 * Real.log (X : ℝ) + 2) ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact hle1.trans (hBoxes ▸ hprod_c)
  have hH2_pos : 0 < H2 W' R0 := lt_of_lt_of_le zero_lt_one (H2_ge_one hW2 (by omega))
  have hm1 := mul_le_mul_of_nonneg_left hprod_sum
    (by positivity : 0 ≤ (106 / 100 : ℝ) * ((1012 / 1000 : ℝ) ^ k) * ((X : ℝ) / ((W'.totient : ℝ) * H2 W' R0 * Real.log (A_last : ℝ))) * Qpair)
  have hm2 := mul_le_mul_of_nonneg_right hcard_act hErrBox_nn
  linarith only [hstep1, hsum_act, hm1, hm2]

end Merikoski4
