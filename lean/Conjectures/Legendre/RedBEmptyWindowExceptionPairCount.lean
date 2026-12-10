import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace RedBEmptyWindowExceptionPairCountAux

lemma prod_primes_dvd_of_forall_dvd {S : Finset ℕ} {N : ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ∣ N) : (∏ p ∈ S, p) ∣ N := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_mem := hS a (Finset.mem_insert_self a s)
    have hs_dvd : (∏ p ∈ s, p) ∣ N := ih (fun p hp => hS p (Finset.mem_insert_of_mem hp))
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      have hp_prime := (hS p (Finset.mem_insert_of_mem hp)).1
      have hne : a ≠ p := fun h => ha (h ▸ hp)
      exact (Nat.coprime_primes ha_mem.1 hp_prime).mpr hne
    exact hcop.mul_dvd_of_dvd_of_dvd ha_mem.2 hs_dvd

lemma prod_primes_Ioc_dvd_choose (n : ℕ) :
    (∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, p) ∣ Nat.choose (2 * n) n := by
  apply prod_primes_dvd_of_forall_dvd
  intro p hp
  have hmem := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
  have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
  refine ⟨hp_prime, ?_⟩
  have hdvd_fac : p ∣ (2 * n).factorial := hp_prime.dvd_factorial.mpr hmem.2
  have hnot_fac : ¬ p ∣ n.factorial := by
    rw [hp_prime.dvd_factorial]
    omega
  have heq : Nat.choose (2 * n) n * (n.factorial * n.factorial) = (2 * n).factorial := by
    have h := Nat.add_choose_mul_factorial_mul_factorial n n
    simpa [two_mul, mul_assoc] using h
  rw [← heq] at hdvd_fac
  rcases hp_prime.dvd_mul.mp hdvd_fac with h1 | h2
  · exact h1
  · rcases hp_prime.dvd_mul.mp h2 with h3 | h4
    · exact False.elim (hnot_fac h3)
    · exact False.elim (hnot_fac h4)

lemma choose_two_mul_le (n : ℕ) : Nat.choose (2 * n) n ≤ 2 ^ (2 * n) := by
  have hsum : ∑ k ∈ Finset.range (2 * n + 1), Nat.choose (2 * n) k = 2 ^ (2 * n) :=
    Nat.sum_range_choose (2 * n)
  rw [← hsum]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))

lemma pow_card_primes_Ioc_le {a j : ℕ} (haj : a ≤ j) :
    (2 ^ a) ^ (((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card) ≤
      2 ^ (2 ^ (j + 1)) := by
  set S := (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime
  have h1 : (2 ^ a) ^ S.card ≤ ∏ p ∈ S, p := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod'
    intro p hp
    have hgt : 2 ^ j < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    have hpow : 2 ^ a ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) haj
    omega
  have h2 : ∏ p ∈ S, p ≤ Nat.choose (2 * 2 ^ j) (2 ^ j) := by
    have hpos : 0 < Nat.choose (2 * 2 ^ j) (2 ^ j) := Nat.choose_pos (by omega)
    have hrew : 2 * 2 ^ j = 2 ^ (j + 1) := by ring
    have hdvd : (∏ p ∈ S, p) ∣ Nat.choose (2 * 2 ^ j) (2 ^ j) := by
      have := prod_primes_Ioc_dvd_choose (2 ^ j)
      simpa [S, hrew] using this
    exact Nat.le_of_dvd hpos hdvd
  have h3 : Nat.choose (2 * 2 ^ j) (2 ^ j) ≤ 2 ^ (2 ^ (j + 1)) := by
    have := choose_two_mul_le (2 ^ j)
    have hrew : 2 * 2 ^ j = 2 ^ (j + 1) := by ring
    simpa [hrew] using this
  exact le_trans (le_trans h1 h2) h3

lemma two_mul_add_two_le_pow (m : ℕ) (hm : 4 ≤ m) : 2 * m + 2 ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 4
    · have : k = 3 := by omega
      subst this
      norm_num
    · have hk4 : 4 ≤ k := by omega
      have hih := ih hk4
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
      omega

lemma sum_two_pow_Ico_le (a b : ℕ) : ∑ j ∈ Finset.Ico a b, (2 : ℕ) ^ (j + 1) ≤ 2 ^ (b + 1) := by
  have h2 : ∑ j ∈ Finset.range b, (2 : ℕ) ^ (j + 1) + 2 = 2 ^ (b + 1) := by
    induction b with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hpow : (2 : ℕ) ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
      omega
  have hsub : Finset.Ico a b ⊆ Finset.range b := fun j hj =>
    Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
  have h1 : ∑ j ∈ Finset.Ico a b, (2 : ℕ) ^ (j + 1) ≤
      ∑ j ∈ Finset.range b, (2 : ℕ) ^ (j + 1) := Finset.sum_le_sum_of_subset hsub
  omega

lemma chebyshev_prime_upper {X : ℕ} (hX : 256 ≤ X) :
    (((Finset.Icc 1 X).filter Nat.Prime).card : ℝ) * Real.log (X : ℝ) ≤ 13 * (X : ℝ) := by
  set k := Nat.log 2 X
  have hk8 : 8 ≤ k := Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 8 ≤ X)
  set a := k / 2
  set b := k + 1
  have ha4 : 4 ≤ a := by omega
  have h2k_le : 2 ^ k ≤ X := Nat.pow_log_le_self 2 (by omega)
  have hX_lt : X < 2 ^ b := Nat.lt_pow_succ_log_self (by norm_num) X
  set P := (Finset.Icc 1 X).filter Nat.Prime
  set P1 := P.filter (fun p => p ≤ 2 ^ a)
  set P2 := P.filter (fun p => ¬ p ≤ 2 ^ a)
  have hP_card : P.card = P1.card + P2.card := by
    exact (Finset.card_filter_add_card_filter_not (s := P) (p := fun p => p ≤ 2 ^ a)).symm
  have hP1_le : P1.card ≤ 2 ^ a := by
    have hsub : P1 ⊆ Finset.Icc 1 (2 ^ a) := by
      intro p hp
      rw [Finset.mem_Icc]
      have hp1 : p ∈ Finset.Icc 1 X := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
      exact ⟨(Finset.mem_Icc.mp hp1).1, (Finset.mem_filter.mp hp).2⟩
    calc P1.card ≤ (Finset.Icc 1 (2 ^ a)).card := Finset.card_le_card hsub
      _ = 2 ^ a := by simp
  have hP2_sub : P2 ⊆ (Finset.Ico a b).biUnion
      (fun j => (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime) := by
    intro p hp
    rw [Finset.mem_biUnion]
    have hp_P : p ∈ P := (Finset.mem_filter.mp hp).1
    have hp_gt : 2 ^ a < p := Nat.lt_of_not_ge (Finset.mem_filter.mp hp).2
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp_P).2
    have hp_leX : p ≤ X := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_P).1).2
    have hp_lt_2b : p < 2 ^ b := lt_of_le_of_lt hp_leX hX_lt
    set j := Nat.log 2 (p - 1)
    have hp1_pos : p - 1 ≠ 0 := by
      have : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by norm_num)
      omega
    have hj_ge : a ≤ j := by
      apply Nat.le_log_of_pow_le (by norm_num)
      omega
    have hj_lt : j < b := by
      by_contra hge
      have hge' : b ≤ j := Nat.le_of_not_lt hge
      have hpow : 2 ^ b ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hge'
      have hle : 2 ^ j ≤ p - 1 := Nat.pow_log_le_self 2 hp1_pos
      omega
    refine ⟨j, Finset.mem_Ico.mpr ⟨hj_ge, hj_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hp_prime⟩⟩
    · have hle : 2 ^ j ≤ p - 1 := Nat.pow_log_le_self 2 hp1_pos
      omega
    · have hlt : p - 1 < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) (p - 1)
      omega
  have hP2_le_sum : P2.card ≤ ∑ j ∈ Finset.Ico a b,
      ((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card :=
    le_trans (Finset.card_le_card hP2_sub) Finset.card_biUnion_le
  have hpow_prod : (2 ^ a) ^ P2.card ≤ 2 ^ (2 ^ (b + 1)) := by
    calc (2 ^ a) ^ P2.card
        ≤ (2 ^ a) ^ (∑ j ∈ Finset.Ico a b,
            ((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card) :=
          Nat.pow_le_pow_right (by positivity) hP2_le_sum
      _ = ∏ j ∈ Finset.Ico a b,
            (2 ^ a) ^ (((Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card) := by
          rw [Finset.prod_pow_eq_pow_sum]
      _ ≤ ∏ j ∈ Finset.Ico a b, (2 : ℕ) ^ (2 ^ (j + 1)) :=
          Finset.prod_le_prod' (fun j hj => pow_card_primes_Ioc_le (Finset.mem_Ico.mp hj).1)
      _ = 2 ^ (∑ j ∈ Finset.Ico a b, (2 : ℕ) ^ (j + 1)) := by
          rw [Finset.prod_pow_eq_pow_sum]
      _ ≤ 2 ^ (2 ^ (b + 1)) := Nat.pow_le_pow_right (by norm_num) (sum_two_pow_Ico_le a b)
  rw [← pow_mul] at hpow_prod
  have haP2 : a * P2.card ≤ 2 ^ (b + 1) := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow_prod
  have h2b1 : 2 ^ (b + 1) = 4 * 2 ^ k := by dsimp [b]; ring
  have haP2_X : a * P2.card ≤ 4 * X := by omega
  have hbP2_X : b * P2.card ≤ 12 * X := by
    have hba : b ≤ 3 * a := by omega
    calc b * P2.card ≤ (3 * a) * P2.card := Nat.mul_le_mul_right _ hba
      _ = 3 * (a * P2.card) := by ring
      _ ≤ 3 * (4 * X) := Nat.mul_le_mul_left 3 haP2_X
      _ = 12 * X := by ring
  have hbP1_X : b * P1.card ≤ X := by
    have hb_le : b ≤ 2 ^ a := by
      have h2a := two_mul_add_two_le_pow a ha4
      omega
    have h2a_sq : 2 ^ a * 2 ^ a ≤ 2 ^ k := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    calc b * P1.card ≤ 2 ^ a * 2 ^ a := Nat.mul_le_mul hb_le hP1_le
      _ ≤ 2 ^ k := h2a_sq
      _ ≤ X := h2k_le
  have hbP_X : b * P.card ≤ 13 * X := by
    rw [hP_card, mul_add]
    omega
  have hlogX_le : Real.log (X : ℝ) ≤ (b : ℝ) := by
    have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
    have hX_le2b : (X : ℝ) ≤ (2 : ℝ) ^ b := by exact_mod_cast le_of_lt hX_lt
    have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    calc Real.log (X : ℝ)
        ≤ Real.log ((2 : ℝ) ^ b) := Real.log_le_log hX_pos hX_le2b
      _ = (b : ℝ) * Real.log 2 := Real.log_pow 2 b
      _ ≤ (b : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2 (by positivity)
      _ = (b : ℝ) := mul_one _
  calc (P.card : ℝ) * Real.log (X : ℝ)
      ≤ (P.card : ℝ) * (b : ℝ) := mul_le_mul_of_nonneg_left hlogX_le (by positivity)
    _ = ((b * P.card : ℕ) : ℝ) := by push_cast; ring
    _ ≤ ((13 * X : ℕ) : ℝ) := by exact_mod_cast hbP_X
    _ = 13 * (X : ℝ) := by push_cast; ring

lemma pow_ten_le_two_pow (L : ℕ) (hL : 60 ≤ L) : L ^ 10 ≤ 2 ^ L := by
  induction L with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 60
    · have : k = 59 := by omega
      subst this
      norm_num
    · have hk60 : 60 ≤ k := by omega
      have hih := ih hk60
      have hstep : 60 * (k + 1) ≤ 61 * k := by omega
      have hpow10 : (60 * (k + 1)) ^ 10 ≤ (61 * k) ^ 10 := Nat.pow_le_pow_left hstep 10
      have h61 : (61 : ℕ) ^ 10 ≤ 2 * 60 ^ 10 := by norm_num
      have hmul : 60 ^ 10 * (k + 1) ^ 10 ≤ 60 ^ 10 * (2 * k ^ 10) := by
        calc 60 ^ 10 * (k + 1) ^ 10
            = (60 * (k + 1)) ^ 10 := by ring
          _ ≤ (61 * k) ^ 10 := hpow10
          _ = 61 ^ 10 * k ^ 10 := by ring
          _ ≤ (2 * 60 ^ 10) * k ^ 10 := Nat.mul_le_mul_right _ h61
          _ = 60 ^ 10 * (2 * k ^ 10) := by ring
      have hle2 : (k + 1) ^ 10 ≤ 2 * k ^ 10 :=
        Nat.le_of_mul_le_mul_left hmul (by positivity)
      calc (k + 1) ^ 10 ≤ 2 * k ^ 10 := hle2
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 hih
        _ = 2 ^ (k + 1) := by ring

open scoped Classical in
lemma odd_prime_powers_bound {M : ℕ} (hM : 2 ^ 60 ≤ M) :
    let P_odd := (Finset.Ioo (M ^ 2) (4 * M ^ 2)).filter
      (fun m => ∃ p k : ℕ, p.Prime ∧ 3 ≤ k ∧ Odd k ∧ p ^ k = m)
    (P_odd.card : ℝ) ≤ 40 * Real.rpow (M : ℝ) (2 / 3 : ℝ) / Real.log (M : ℝ) := by
  intro P_odd
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hM_gt1 : (1 : ℝ) < (M : ℝ) := by
    have : (2 : ℕ) ≤ M := le_trans (by norm_num) hM
    exact_mod_cast (by omega : 1 < M)
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos hM_gt1
  set r23 : ℝ := Real.rpow (M : ℝ) (2 / 3 : ℝ)
  have hr23_pos : 0 < r23 := Real.rpow_pos_of_pos hM_pos _
  have hr23_cube : r23 ^ 3 = (M : ℝ) ^ 2 := by
    calc r23 ^ 3 = Real.rpow (Real.rpow (M : ℝ) (2 / 3 : ℝ)) (3 : ℕ) :=
          (Real.rpow_natCast r23 3).symm
      _ = Real.rpow (M : ℝ) ((2 / 3 : ℝ) * (3 : ℕ)) :=
          (Real.rpow_mul (le_of_lt hM_pos) (2 / 3 : ℝ) (3 : ℕ)).symm
      _ = Real.rpow (M : ℝ) (2 : ℕ) := by norm_num
      _ = (M : ℝ) ^ 2 := Real.rpow_natCast (M : ℝ) 2
  have hr23_ge : (2 : ℝ) ^ 40 ≤ r23 := by
    by_contra hlt
    have hlt' : r23 < (2 : ℝ) ^ 40 := lt_of_not_ge hlt
    have hcube_lt : r23 ^ 3 < ((2 : ℝ) ^ 40) ^ 3 :=
      pow_lt_pow_left₀ hlt' (le_of_lt hr23_pos) (by norm_num)
    have hM2_ge : ((2 : ℝ) ^ 40) ^ 3 ≤ (M : ℝ) ^ 2 := by
      have hM_ge : (2 : ℝ) ^ 60 ≤ (M : ℝ) := by exact_mod_cast hM
      have h1 : ((2 : ℝ) ^ 60) ^ 2 ≤ (M : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hM_ge 2
      have h2 : ((2 : ℝ) ^ 40) ^ 3 = ((2 : ℝ) ^ 60) ^ 2 := by ring
      linarith
    linarith
  set X : ℕ := Nat.floor (2 * r23)
  have hX_le : (X : ℝ) ≤ 2 * r23 := Nat.floor_le (by positivity)
  have hX_ge_r23 : r23 ≤ (X : ℝ) := by
    have hlt : 2 * r23 < (X : ℝ) + 1 := Nat.lt_floor_add_one (2 * r23)
    have h1 : (1 : ℝ) ≤ r23 := le_trans (by norm_num) hr23_ge
    linarith
  have hX_ge256 : 256 ≤ X := by
    have h1 : (256 : ℝ) ≤ (X : ℝ) := le_trans (by norm_num) (le_trans hr23_ge hX_ge_r23)
    exact_mod_cast h1
  set L : ℕ := Nat.log 2 M
  have hL60 : 60 ≤ L := Nat.le_log_of_pow_le (by norm_num) hM
  have h2L_le : 2 ^ L ≤ M := Nat.pow_log_le_self 2 (by omega)
  have hM_lt2L1 : M < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) M
  set Y : ℕ := 2 ^ ((2 * L + 4) / 5 + 1)
  set P_cubes := (Finset.Icc 1 X).filter Nat.Prime
  set S_cubes := P_cubes.image (fun p => p ^ 3)
  set S_high := ((Finset.range Y).product (Finset.range (2 * L + 4))).image (fun pk => pk.1 ^ pk.2)
  have hP_odd_sub : P_odd ⊆ S_cubes ∪ S_high := by
    intro m hm
    rw [Finset.mem_union]
    have hm_lt : m < 4 * M ^ 2 := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hm).1).2
    rcases (Finset.mem_filter.mp hm).2 with ⟨p, k, hp, hk3, hkodd, rfl⟩
    by_cases hk_eq3 : k = 3
    · left
      subst hk_eq3
      rw [Finset.mem_image]
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_lt.le, ?_⟩, hp⟩, rfl⟩
      have hp3R : (p : ℝ) ^ 3 ≤ (2 * r23) ^ 3 := by
        have h1 : (p : ℝ) ^ 3 ≤ 4 * (M : ℝ) ^ 2 := by exact_mod_cast le_of_lt hm_lt
        have h2 : (2 * r23) ^ 3 = 8 * (M : ℝ) ^ 2 := by
          calc (2 * r23) ^ 3 = 8 * r23 ^ 3 := by ring
            _ = 8 * (M : ℝ) ^ 2 := by rw [hr23_cube]
        have hM2_nn : (0 : ℝ) ≤ (M : ℝ) ^ 2 := by positivity
        linarith
      have hpR : (p : ℝ) ≤ 2 * r23 := by
        by_contra hgt
        have hgt' : 2 * r23 < (p : ℝ) := lt_of_not_ge hgt
        have := pow_lt_pow_left₀ hgt' (by positivity) (by norm_num : 3 ≠ 0)
        linarith
      exact Nat.le_floor hpR
    · right
      have hk5 : 5 ≤ k := by
        rcases hkodd with ⟨t, rfl⟩
        omega
      have h4M2_lt : 4 * M ^ 2 < 2 ^ (2 * L + 4) := by
        have h1 : M ^ 2 < (2 ^ (L + 1)) ^ 2 := Nat.pow_lt_pow_left hM_lt2L1 (by norm_num)
        have h2 : 4 * (2 ^ (L + 1)) ^ 2 = 2 ^ (2 * L + 4) := by ring
        omega
      have hk_lt : k < 2 * L + 4 := by
        have h2k_le : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
        have h2k_lt : 2 ^ k < 2 ^ (2 * L + 4) := lt_of_le_of_lt h2k_le (lt_trans hm_lt h4M2_lt)
        exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2k_lt
      have hp_lt : p < Y := by
        have hp5_lt : p ^ 5 < 2 ^ (2 * L + 4) :=
          lt_trans (lt_of_le_of_lt (Nat.pow_le_pow_right hp.pos hk5) hm_lt) h4M2_lt
        have hY5_ge : 2 ^ (2 * L + 4) ≤ Y ^ 5 := by
          dsimp [Y]
          rw [← pow_mul]
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
        have hp5_lt_Y5 : p ^ 5 < Y ^ 5 := lt_of_lt_of_le hp5_lt hY5_ge
        by_contra hge
        have hge' : Y ≤ p := Nat.le_of_not_lt hge
        have := Nat.pow_le_pow_left hge' 5
        omega
      rw [Finset.mem_image]
      exact ⟨(p, k), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hp_lt, Finset.mem_range.mpr hk_lt⟩, rfl⟩
  have hcard_le : P_odd.card ≤ P_cubes.card + Y * (2 * L + 4) := by
    calc P_odd.card
        ≤ (S_cubes ∪ S_high).card := Finset.card_le_card hP_odd_sub
      _ ≤ S_cubes.card + S_high.card := Finset.card_union_le _ _
      _ ≤ P_cubes.card + ((Finset.range Y).product (Finset.range (2 * L + 4))).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = P_cubes.card + Y * (2 * L + 4) := by simp
  have hcubes_le : (P_cubes.card : ℝ) ≤ 39 * r23 / Real.log (M : ℝ) := by
    have hcheb := chebyshev_prime_upper hX_ge256
    have hlogX_ge : (2 / 3 : ℝ) * Real.log (M : ℝ) ≤ Real.log (X : ℝ) := by
      have h1 : Real.log r23 ≤ Real.log (X : ℝ) := Real.log_le_log hr23_pos hX_ge_r23
      have h2 : Real.log r23 = (2 / 3 : ℝ) * Real.log (M : ℝ) := Real.log_rpow hM_pos (2 / 3 : ℝ)
      linarith
    have h1 : (P_cubes.card : ℝ) * ((2 / 3 : ℝ) * Real.log (M : ℝ)) ≤ 26 * r23 := by
      calc (P_cubes.card : ℝ) * ((2 / 3 : ℝ) * Real.log (M : ℝ))
          ≤ (P_cubes.card : ℝ) * Real.log (X : ℝ) :=
            mul_le_mul_of_nonneg_left hlogX_ge (by positivity)
        _ ≤ 13 * (X : ℝ) := hcheb
        _ ≤ 13 * (2 * r23) := by linarith
        _ = 26 * r23 := by ring
    rw [le_div_iff₀ hlogM_pos]
    linarith
  have hhigh_le : ((Y * (2 * L + 4) : ℕ) : ℝ) ≤ r23 / Real.log (M : ℝ) := by
    have hY5 : Y ^ 5 ≤ 512 * M ^ 2 := by
      dsimp [Y]
      rw [← pow_mul]
      have hexp : ((2 * L + 4) / 5 + 1) * 5 ≤ 2 * L + 9 := by omega
      calc 2 ^ (((2 * L + 4) / 5 + 1) * 5)
          ≤ 2 ^ (2 * L + 9) := Nat.pow_le_pow_right (by norm_num) hexp
        _ = 512 * (2 ^ L) ^ 2 := by ring
        _ ≤ 512 * M ^ 2 := Nat.mul_le_mul_left 512 (Nat.pow_le_pow_left h2L_le 2)
    have hL_quad : (2 * L + 4) * (L + 1) ≤ 4 * L ^ 2 := by nlinarith
    have hL10 : L ^ 10 ≤ 2 ^ L := pow_ten_le_two_pow L hL60
    have hpow15 : (Y * (2 * L + 4) * (L + 1)) ^ 15 ≤ M ^ 10 := by
      have hY15 : Y ^ 15 ≤ 512 ^ 3 * M ^ 6 := by
        calc Y ^ 15 = (Y ^ 5) ^ 3 := by ring
          _ ≤ (512 * M ^ 2) ^ 3 := Nat.pow_le_pow_left hY5 3
          _ = 512 ^ 3 * M ^ 6 := by ring
      have h512_4 : 512 ^ 3 * 4 ^ 15 ≤ 2 ^ L := by
        have h1 : (512 : ℕ) ^ 3 * 4 ^ 15 = 2 ^ 57 := by norm_num
        rw [h1]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have hL30 : L ^ 30 ≤ 2 ^ (3 * L) := by
        calc L ^ 30 = (L ^ 10) ^ 3 := by ring
          _ ≤ (2 ^ L) ^ 3 := Nat.pow_le_pow_left hL10 3
          _ = 2 ^ (3 * L) := by ring
      have h2L4 : 2 ^ (4 * L) ≤ M ^ 4 := by
        calc 2 ^ (4 * L) = (2 ^ L) ^ 4 := by ring
          _ ≤ M ^ 4 := Nat.pow_le_pow_left h2L_le 4
      calc (Y * (2 * L + 4) * (L + 1)) ^ 15
          = Y ^ 15 * ((2 * L + 4) * (L + 1)) ^ 15 := by ring
        _ ≤ (512 ^ 3 * M ^ 6) * (4 * L ^ 2) ^ 15 :=
            Nat.mul_le_mul hY15 (Nat.pow_le_pow_left hL_quad 15)
        _ = M ^ 6 * ((512 ^ 3 * 4 ^ 15) * L ^ 30) := by ring
        _ ≤ M ^ 6 * (2 ^ L * 2 ^ (3 * L)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul h512_4 hL30)
        _ = M ^ 6 * 2 ^ (4 * L) := by rw [← pow_add]; congr 2; ring
        _ ≤ M ^ 6 * M ^ 4 := Nat.mul_le_mul_left _ h2L4
        _ = M ^ 10 := by ring
    have hpow15R : (((Y * (2 * L + 4) : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ)) ^ 15 ≤ r23 ^ 15 := by
      have h1 : (((Y * (2 * L + 4) : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ)) ^ 15 ≤ (M : ℝ) ^ 10 := by
        have hcast : ((Y * (2 * L + 4) * (L + 1) : ℕ) : ℝ) ^ 15 ≤ ((M ^ 10 : ℕ) : ℝ) := by
          exact_mod_cast hpow15
        simpa [Nat.cast_mul, Nat.cast_pow] using hcast
      have h2 : r23 ^ 15 = (M : ℝ) ^ 10 := by
        calc r23 ^ 15 = (r23 ^ 3) ^ 5 := by ring
          _ = ((M : ℝ) ^ 2) ^ 5 := by rw [hr23_cube]
          _ = (M : ℝ) ^ 10 := by ring
      linarith
    have hprod_le : ((Y * (2 * L + 4) : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) ≤ r23 := by
      by_contra hgt
      have hgt' : r23 < ((Y * (2 * L + 4) : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) := lt_of_not_ge hgt
      have := pow_lt_pow_left₀ hgt' (le_of_lt hr23_pos) (by norm_num : 15 ≠ 0)
      linarith
    have hlogM_le : Real.log (M : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by
      have hM_le : (M : ℝ) ≤ (2 : ℝ) ^ (L + 1) := by exact_mod_cast le_of_lt hM_lt2L1
      have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      calc Real.log (M : ℝ)
          ≤ Real.log ((2 : ℝ) ^ (L + 1)) := Real.log_le_log hM_pos hM_le
        _ = ((L + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (L + 1)
        _ ≤ ((L + 1 : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2 (by positivity)
        _ = ((L + 1 : ℕ) : ℝ) := mul_one _
    rw [le_div_iff₀ hlogM_pos]
    calc ((Y * (2 * L + 4) : ℕ) : ℝ) * Real.log (M : ℝ)
        ≤ ((Y * (2 * L + 4) : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hlogM_le (by positivity)
      _ ≤ r23 := hprod_le
  have hcard_leR : (P_odd.card : ℝ) ≤ (P_cubes.card : ℝ) + ((Y * (2 * L + 4) : ℕ) : ℝ) := by
    exact_mod_cast hcard_le
  have hsum40 : 39 * r23 / Real.log (M : ℝ) + r23 / Real.log (M : ℝ) =
      40 * r23 / Real.log (M : ℝ) := by ring
  linarith

lemma delta_log_eq {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * Real.log ((n : ℝ) ^ 2) -
      (2 * (n : ℝ) + 1) * Real.log ((n : ℝ) * (n + 1 : ℕ)) +
      ((n : ℝ) + 1) * Real.log (((n : ℝ) + 1) ^ 2) =
    Real.log (1 + 1 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  rw [hcast, Real.log_pow, Real.log_pow, Real.log_mul (ne_of_gt hn_pos) (ne_of_gt hn1_pos)]
  have h1 : (1 : ℝ) + 1 / (n : ℝ) = ((n : ℝ) + 1) / (n : ℝ) := by
    field_simp
  rw [h1, Real.log_div (ne_of_gt hn1_pos) (ne_of_gt hn_pos)]
  push_cast
  ring

lemma delta_H_zero_of_le {n m : ℕ} (hn : 1 ≤ n) (hm1 : 1 ≤ m) (hm : m ≤ n ^ 2) :
    (n : ℝ) * max 0 ((m : ℝ)⁻¹ - ((n : ℝ) ^ 2)⁻¹) -
      (2 * (n : ℝ) + 1) * max 0 ((m : ℝ)⁻¹ - ((n : ℝ) * (n + 1 : ℕ))⁻¹) +
      ((n : ℝ) + 1) * max 0 ((m : ℝ)⁻¹ - (((n : ℝ) + 1) ^ 2)⁻¹) = 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  have hmR : (m : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hm
  have hle1 : (m : ℝ) ≤ (n : ℝ) * ((n : ℝ) + 1) := by nlinarith
  have hle2 : (m : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
  have h1 : 0 ≤ (m : ℝ)⁻¹ - ((n : ℝ) ^ 2)⁻¹ :=
    sub_nonneg.mpr (inv_anti₀ hm_pos hmR)
  have h2 : 0 ≤ (m : ℝ)⁻¹ - ((n : ℝ) * ((n : ℝ) + 1))⁻¹ :=
    sub_nonneg.mpr (inv_anti₀ hm_pos hle1)
  have h3 : 0 ≤ (m : ℝ)⁻¹ - (((n : ℝ) + 1) ^ 2)⁻¹ :=
    sub_nonneg.mpr (inv_anti₀ hm_pos hle2)
  rw [hcast, max_eq_right h1, max_eq_right h2, max_eq_right h3]
  field_simp
  ring

lemma delta_H_zero_of_ge {n m : ℕ} (hn : 1 ≤ n) (hm : (n + 1) ^ 2 ≤ m) :
    (n : ℝ) * max 0 ((m : ℝ)⁻¹ - ((n : ℝ) ^ 2)⁻¹) -
      (2 * (n : ℝ) + 1) * max 0 ((m : ℝ)⁻¹ - ((n : ℝ) * (n + 1 : ℕ))⁻¹) +
      ((n : ℝ) + 1) * max 0 ((m : ℝ)⁻¹ - (((n : ℝ) + 1) ^ 2)⁻¹) = 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  have hmR : ((n : ℝ) + 1) ^ 2 ≤ (m : ℝ) := by
    have : (((n + 1) ^ 2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    simpa [Nat.cast_pow, Nat.cast_add] using this
  have hge1 : (n : ℝ) ^ 2 ≤ (m : ℝ) := by nlinarith
  have hge2 : (n : ℝ) * ((n : ℝ) + 1) ≤ (m : ℝ) := by nlinarith
  have h1 : (m : ℝ)⁻¹ - ((n : ℝ) ^ 2)⁻¹ ≤ 0 :=
    sub_nonpos.mpr (inv_anti₀ (by positivity) hge1)
  have h2 : (m : ℝ)⁻¹ - ((n : ℝ) * ((n : ℝ) + 1))⁻¹ ≤ 0 :=
    sub_nonpos.mpr (inv_anti₀ (by positivity) hge2)
  have h3 : (m : ℝ)⁻¹ - (((n : ℝ) + 1) ^ 2)⁻¹ ≤ 0 :=
    sub_nonpos.mpr (inv_anti₀ (by positivity) hmR)
  rw [hcast, max_eq_left h1, max_eq_left h2, max_eq_left h3]
  ring

lemma sum_Icc_H_eq_sum_Icc_sq {f : ℕ → ℝ} {k K : ℕ} (hk : 1 ≤ k) (hkK : k ≤ K) :
    (∑ m ∈ Finset.Icc 1 ⌊(k : ℝ)⌋₊, f m * max 0 ((m : ℝ)⁻¹ - ((k : ℝ))⁻¹)) =
    ∑ m ∈ Finset.Icc 1 K, f m * max 0 ((m : ℝ)⁻¹ - ((k : ℝ))⁻¹) := by
  rw [Nat.floor_natCast]
  apply Finset.sum_subset
  · intro m hm
    rw [Finset.mem_Icc] at hm ⊢
    exact ⟨hm.1, le_trans hm.2 hkK⟩
  · intro m hm hnot
    rw [Finset.mem_Icc] at hm hnot
    have hgt : k < m := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hle : (m : ℝ)⁻¹ - (k : ℝ)⁻¹ ≤ 0 :=
      sub_nonpos.mpr (inv_anti₀ hk_pos (by exact_mod_cast le_of_lt hgt))
    rw [max_eq_left hle, mul_zero]

end RedBEmptyWindowExceptionPairCountAux

theorem Conjectures.Legendre.RedBEmptyWindowExceptionPairCount : (by
  classical
  exact
    let beta (q d m : ℕ) : ℝ :=
      if m % q = 1 then
        ArithmeticFunction.vonMangoldt m *
          (if d ∣ m then 1 else if ∃ j ∈ Finset.range d, j ^ 2 % d = m % d then 0 else 2)
      else 0
    let H (x : ℝ) (m : ℕ) : ℝ := max 0 ((m : ℝ)⁻¹ - x⁻¹)
    let R (q d : ℕ) (x : ℝ) : ℝ :=
      (∑ m ∈ Finset.Icc 1 ⌊x⌋₊, beta q d m * H x m) - Real.log x / (Nat.totient q : ℝ)
    let delta (G : ℝ → ℝ) (n : ℕ) : ℝ :=
      (n : ℝ) * G ((n : ℝ) ^ 2) - (2 * (n : ℝ) + 1) * G ((n : ℝ) * (n + 1 : ℕ)) +
        ((n : ℝ) + 1) * G (((n : ℝ) + 1) ^ 2)

    ∃ C : ℝ, 0<C ∧ ∃ M₀ : ℕ, 3≤M₀ ∧ ∀ M≥M₀,
      let W := ((Finset.Ico M (2*M)).product (Finset.Icc M (4*M))).filter (fun nr =>
        let n := nr.1
        let r := nr.2
        let Q := 18480*r
        r.Prime ∧ n≤r ∧ r≤2*n ∧
          (∀ m ∈ Finset.Ioc (n^2) (n^2+2*n), ¬m.Prime) ∧
          (∃ d : ℕ, d.Prime ∧ d % Q = Q / 2 - 1 ∧
            -delta (R Q d) n < Real.log (1+1/(n : ℝ))/(Nat.totient Q : ℝ)))
      (W.card : ℝ) ≤ C*Real.rpow (M : ℝ) (2/3 : ℝ)/Real.log (M : ℝ)) := by
  classical
  intro beta H R delta
  refine ⟨40, by norm_num, 2 ^ 60, by norm_num, ?_⟩
  intro M hM W
  set P_odd := (Finset.Ioo (M ^ 2) (4 * M ^ 2)).filter
    (fun m => ∃ p k : ℕ, p.Prime ∧ 3 ≤ k ∧ Odd k ∧ p ^ k = m)
  have hwitness : ∀ nr ∈ W, ∃ m ∈ P_odd,
      m ∈ Finset.Ioc (nr.1 ^ 2) (nr.1 ^ 2 + 2 * nr.1) ∧ nr.2 ∣ m - 1 := by
    intro nr hnr
    have hmem_prod := (Finset.mem_filter.mp hnr).1
    have hcond := (Finset.mem_filter.mp hnr).2
    set n := nr.1
    set r := nr.2
    set Q := 18480 * r
    have hn_Ico := Finset.mem_Ico.mp (Finset.mem_product.mp hmem_prod).1
    have hn_ge3 : 3 ≤ n := le_trans (by norm_num) (le_trans hM hn_Ico.1)
    have hn1 : 1 ≤ n := by omega
    rcases hcond with ⟨hr_prime, hnr_le, hr2n, hno_prime, d, _hd_prime, _hd_mod, hdelta_lt⟩
    have hdelta_S_pos : 0 < delta (fun x => ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, beta Q d m * H x m) n := by
      have hdecomp : delta (R Q d) n =
          delta (fun x => ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, beta Q d m * H x m) n -
            delta Real.log n / (Nat.totient Q : ℝ) := by
        dsimp [delta, R]
        ring
      have hdl : delta Real.log n = Real.log (1 + 1 / (n : ℝ)) :=
        RedBEmptyWindowExceptionPairCountAux.delta_log_eq hn1
      rw [hdecomp, hdl] at hdelta_lt
      linarith
    have hS1 : (∑ m ∈ Finset.Icc 1 ⌊((n : ℝ) ^ 2)⌋₊, beta Q d m * H ((n : ℝ) ^ 2) m) =
        ∑ m ∈ Finset.Icc 1 ((n + 1) ^ 2), beta Q d m * H ((n : ℝ) ^ 2) m := by
      have hcast : ((n ^ 2 : ℕ) : ℝ) = (n : ℝ) ^ 2 := by push_cast; ring
      rw [← hcast]
      exact RedBEmptyWindowExceptionPairCountAux.sum_Icc_H_eq_sum_Icc_sq
        (by nlinarith) (by nlinarith)
    have hS2 : (∑ m ∈ Finset.Icc 1 ⌊(n : ℝ) * (n + 1 : ℕ)⌋₊,
          beta Q d m * H ((n : ℝ) * (n + 1 : ℕ)) m) =
        ∑ m ∈ Finset.Icc 1 ((n + 1) ^ 2), beta Q d m * H ((n : ℝ) * (n + 1 : ℕ)) m := by
      have hcast : ((n * (n + 1) : ℕ) : ℝ) = (n : ℝ) * (n + 1 : ℕ) := by push_cast; ring
      rw [← hcast]
      exact RedBEmptyWindowExceptionPairCountAux.sum_Icc_H_eq_sum_Icc_sq
        (by nlinarith) (by nlinarith)
    have hS3 : (∑ m ∈ Finset.Icc 1 ⌊((n : ℝ) + 1) ^ 2⌋₊,
          beta Q d m * H (((n : ℝ) + 1) ^ 2) m) =
        ∑ m ∈ Finset.Icc 1 ((n + 1) ^ 2), beta Q d m * H (((n : ℝ) + 1) ^ 2) m := by
      have hcast : (((n + 1) ^ 2 : ℕ) : ℝ) = ((n : ℝ) + 1) ^ 2 := by push_cast; ring
      rw [← hcast]
      exact RedBEmptyWindowExceptionPairCountAux.sum_Icc_H_eq_sum_Icc_sq
        (by nlinarith) le_rfl
    have hsum_eq : delta (fun x => ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, beta Q d m * H x m) n =
        ∑ m ∈ Finset.Icc 1 ((n + 1) ^ 2), beta Q d m * delta (fun x => H x m) n := by
      dsimp [delta]
      rw [hS1, hS2, hS3, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro m _
      ring
    rw [hsum_eq] at hdelta_S_pos
    have hex : ∃ m ∈ Finset.Icc 1 ((n + 1) ^ 2), beta Q d m * delta (fun x => H x m) n ≠ 0 := by
      by_contra hall
      have hzero : ∑ m ∈ Finset.Icc 1 ((n + 1) ^ 2),
          beta Q d m * delta (fun x => H x m) n = 0 := by
        apply Finset.sum_eq_zero
        intro m hm
        by_contra hne
        exact hall ⟨m, hm, hne⟩
      linarith
    rcases hex with ⟨m, hm_Icc, hterm_ne⟩
    have hbeta_ne : beta Q d m ≠ 0 := left_ne_zero_of_mul hterm_ne
    have hdel_ne : delta (fun x => H x m) n ≠ 0 := right_ne_zero_of_mul hterm_ne
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm_Icc).1
    have hm_le_sq : m ≤ (n + 1) ^ 2 := (Finset.mem_Icc.mp hm_Icc).2
    have hm_gt : n ^ 2 < m := by
      by_contra hle
      have := RedBEmptyWindowExceptionPairCountAux.delta_H_zero_of_le hn1 hm1 (Nat.le_of_not_lt hle)
      exact hdel_ne this
    have hm_lt : m < (n + 1) ^ 2 := by
      by_contra hge
      have := RedBEmptyWindowExceptionPairCountAux.delta_H_zero_of_ge hn1 (Nat.le_of_not_lt hge)
      exact hdel_ne this
    have hm_Ioc : m ∈ Finset.Ioc (n ^ 2) (n ^ 2 + 2 * n) := by
      rw [Finset.mem_Ioc]
      constructor
      · exact hm_gt
      · have : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
        omega
    have hmod1 : m % Q = 1 := by
      by_contra hne
      apply hbeta_ne
      dsimp [beta]
      rw [if_neg hne]
    have hrdvd : r ∣ m - 1 := by
      have hQ1 : Q ∣ m - 1 := by
        have hdiv := Nat.div_add_mod m Q
        rw [hmod1] at hdiv
        refine ⟨m / Q, ?_⟩
        omega
      exact dvd_trans ⟨18480, by dsimp [Q]; ring⟩ hQ1
    have hvm_ne : ArithmeticFunction.vonMangoldt m ≠ 0 := by
      by_contra h0
      apply hbeta_ne
      dsimp [beta]
      rw [if_pos hmod1, h0, zero_mul]
    have hpp : IsPrimePow m := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hvm_ne
    rcases hpp with ⟨p, k, hp_prime', hk_pos, hpk⟩
    have hp_prime : p.Prime := Nat.prime_iff.mpr hp_prime'
    have hk_ne1 : k ≠ 1 := by
      intro hk1
      subst hk1
      rw [pow_one] at hpk
      exact hno_prime m hm_Ioc (hpk ▸ hp_prime)
    have hk_odd : Odd k := by
      by_contra hnot_odd
      have heven : Even k := Nat.not_odd_iff_even.mp hnot_odd
      rcases heven with ⟨j, rfl⟩
      have hsq : m = (p ^ j) ^ 2 := by
        rw [← hpk, pow_add, sq]
      have hgt_s : n < p ^ j := by
        by_contra hle
        have hle' : p ^ j ≤ n := Nat.le_of_not_lt hle
        have := Nat.pow_le_pow_left hle' 2
        omega
      have hge_s : n + 1 ≤ p ^ j := by omega
      have := Nat.pow_le_pow_left hge_s 2
      omega
    have hk3 : 3 ≤ k := by
      rcases hk_odd with ⟨t, rfl⟩
      omega
    have hm_Ioo : m ∈ Finset.Ioo (M ^ 2) (4 * M ^ 2) := by
      rw [Finset.mem_Ioo]
      have h1 : M ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hn_Ico.1 2
      have h2 : (n + 1) ^ 2 ≤ (2 * M) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h3 : (2 * M) ^ 2 = 4 * M ^ 2 := by ring
      omega
    exact ⟨m, Finset.mem_filter.mpr ⟨hm_Ioo, p, k, hp_prime, hk3, hk_odd, hpk⟩, hm_Ioc, hrdvd⟩
  choose f hf_mem hf_Ioc hf_dvd using hwitness
  have hmaps : ∀ nr ∈ W, (if h : nr ∈ W then f nr h else 0) ∈ P_odd := by
    intro nr hnr
    rw [dif_pos hnr]
    exact hf_mem nr hnr
  have hinj : Set.InjOn (fun nr => if h : nr ∈ W then f nr h else 0) (W : Set (ℕ × ℕ)) := by
    intro x hx y hy hxy
    have hxW : x ∈ W := hx
    have hyW : y ∈ W := hy
    dsimp only at hxy
    rw [dif_pos hxW, dif_pos hyW] at hxy
    set m := f x hxW
    have hx_Ioc := Finset.mem_Ioc.mp (hf_Ioc x hxW)
    have hy_Ioc := Finset.mem_Ioc.mp (by simpa [m, hxy] using hf_Ioc y hyW)
    have hn_eq : x.1 = y.1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : (x.1 + 1) ^ 2 ≤ y.1 ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have h2 : (x.1 + 1) ^ 2 = x.1 ^ 2 + 2 * x.1 + 1 := by ring
        omega
      · have h1 : (y.1 + 1) ^ 2 ≤ x.1 ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have h2 : (y.1 + 1) ^ 2 = y.1 ^ 2 + 2 * y.1 + 1 := by ring
        omega
    have hr_eq : x.2 = y.2 := by
      by_contra hne
      have hx_cond := (Finset.mem_filter.mp hxW).2
      have hy_cond := (Finset.mem_filter.mp hyW).2
      have hrx_p : x.2.Prime := hx_cond.1
      have hry_p : y.2.Prime := hy_cond.1
      have hcop : Nat.Coprime x.2 y.2 := (Nat.coprime_primes hrx_p hry_p).mpr hne
      have hdvd_x : x.2 ∣ m - 1 := hf_dvd x hxW
      have hdvd_y : y.2 ∣ m - 1 := by simpa [m, hxy] using hf_dvd y hyW
      have hdvd_prod : x.2 * y.2 ∣ m - 1 := hcop.mul_dvd_of_dvd_of_dvd hdvd_x hdvd_y
      have hx_M : M ≤ x.1 := (Finset.mem_Ico.mp (Finset.mem_product.mp (Finset.mem_filter.mp hxW).1).1).1
      have hx_ge3 : 3 ≤ x.1 := le_trans (by norm_num) (le_trans hM hx_M)
      have hm_gt_x : x.1 ^ 2 < m := hx_Ioc.1
      have hm_le_x : m ≤ x.1 ^ 2 + 2 * x.1 := hx_Ioc.2
      have hx2_ge9 : 9 ≤ x.1 ^ 2 := by
        have := Nat.pow_le_pow_left hx_ge3 2
        omega
      have hm1_pos : 0 < m - 1 := by omega
      have hprod_le : x.2 * y.2 ≤ m - 1 := Nat.le_of_dvd hm1_pos hdvd_prod
      have hrx_ge : x.1 ≤ x.2 := hx_cond.2.1
      have hry_ge : x.1 ≤ y.2 := by rw [hn_eq]; exact hy_cond.2.1
      have hrx_odd : x.2 % 2 = 1 := by
        rcases hrx_p.eq_two_or_odd with h2 | hodd
        · omega
        · exact hodd
      have hry_odd : y.2 % 2 = 1 := by
        rcases hry_p.eq_two_or_odd with h2 | hodd
        · omega
        · exact hodd
      have hexp : x.1 * (x.1 + 2) = x.1 ^ 2 + 2 * x.1 := by ring
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hstep : x.1 + 2 ≤ y.2 := by omega
        have hmul : x.1 * (x.1 + 2) ≤ x.2 * y.2 := Nat.mul_le_mul hrx_ge hstep
        omega
      · have hstep : x.1 + 2 ≤ x.2 := by omega
        have hmul : (x.1 + 2) * x.1 ≤ x.2 * y.2 := Nat.mul_le_mul hstep hry_ge
        have hexp' : (x.1 + 2) * x.1 = x.1 ^ 2 + 2 * x.1 := by ring
        omega
    exact Prod.ext hn_eq hr_eq
  have hW_card : W.card ≤ P_odd.card :=
    Finset.card_le_card_of_injOn (fun nr => if h : nr ∈ W then f nr h else 0) hmaps hinj
  have hW_cardR : (W.card : ℝ) ≤ (P_odd.card : ℝ) := by exact_mod_cast hW_card
  exact le_trans hW_cardR (RedBEmptyWindowExceptionPairCountAux.odd_prime_powers_bound hM)
