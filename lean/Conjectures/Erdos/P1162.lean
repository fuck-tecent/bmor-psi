import Conjectures.Erdos.P1162.P26
import Conjectures.Erdos.P1162.P58
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-
Adapted from plasma-ai/erdos-1162 (Apache-2.0 License).
-/

open Filter

private theorem benchmark_le_pow_mul (n : ℕ) (hn : 2 ≤ n) :
    Erdos1162.subgroupCountBenchmark n ≤
      ((n : ℝ) + 2) ^ (n + 8) * (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16) := by
  let R := n / 2
  have hRn : R ≤ n := Nat.div_le_self n 2
  have hR : (R : ℝ) ≤ (n : ℝ) / 2 := by
    have h' : (n / 2 : ℕ) * 2 ≤ n := Nat.div_mul_le_self n 2
    have h'' : ((n / 2 : ℕ) : ℝ) * 2 ≤ n := by exact_mod_cast h'
    linarith
  have hG : (Nat.card (Submodule (ZMod 2) (Fin R → ZMod 2)) : ℝ) ≤
      4 * ((n : ℝ) + 1) * (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16) := by
    apply (Erdos1162.card_binarySubspace_le_quadratic R).trans
    apply mul_le_mul _ (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) (by positivity) (by positivity)
    · gcongr
    · nlinarith only [pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) R) hR 2]
  have hP : ∑ p ∈ Erdos1162.profileFiber R (decide (n % 2 = 1)), Erdos1162.profileWeight p ≤
      2 * ((n : ℝ) + 1) ^ 4 := by
    have horb : ∀ {d : ℕ}, 0 < d → ∀ k : ℕ, Erdos1162.orbitWeight d k ≤ 1 := by
      intro d hd k
      have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have hfac : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
      unfold Erdos1162.orbitWeight
      apply (div_le_one (by positivity)).mpr
      exact (pow_le_one₀ (by positivity) (by simpa using one_div_le_one_div_of_le zero_lt_one hd')).trans hfac
    have hpw : ∀ p : Erdos1162.OrbitProfile, Erdos1162.profileWeight p ≤ 1 := by
      intro p
      have hm : (1 / 6 : ℝ) ^ p.2.toNat ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      unfold Erdos1162.profileWeight
      calc
        _ ≤ (1 : ℝ) * 1 * 1 * 1 * 1 := by
          gcongr <;> first
            | exact horb (by decide) _
            | unfold Erdos1162.orbitWeight; positivity
        _ = _ := by norm_num
    have heven : ∀ s : ℕ, (Erdos1162.evenProfileFiber R s).card ≤ (R + 1) ^ 4 := by
      intro s
      unfold Erdos1162.evenProfileFiber
      dsimp only
      refine (Finset.card_filter_le _ _).trans_eq ?_
      simp only [Finset.card_product, Finset.card_range]
      ring
    have hcard : (Erdos1162.profileFiber R (decide (n % 2 = 1))).card ≤ 2 * (R + 1) ^ 4 := by
      unfold Erdos1162.profileFiber
      calc
        _ ≤ _ := Finset.card_union_le _ _
        _ ≤ (R + 1) ^ 4 + (R + 1) ^ 4 := by
          apply Nat.add_le_add
          · simpa only [Finset.card_product, Finset.card_singleton, mul_one] using heven 0
          · cases decide (n % 2 = 1)
            · simp
            · simpa only [Bool.true_eq, ite_true, Finset.card_product, Finset.card_singleton, mul_one] using heven 1
        _ = _ := by ring
    calc
      _ ≤ ∑ _p ∈ Erdos1162.profileFiber R (decide (n % 2 = 1)), (1 : ℝ) :=
        Finset.sum_le_sum fun p _ => hpw p
      _ ≤ 2 * ((R : ℝ) + 1) ^ 4 := by
        simpa using (show ((Erdos1162.profileFiber R (decide (n % 2 = 1))).card : ℝ) ≤ 2 * ((R : ℝ) + 1) ^ 4 by
          exact_mod_cast hcard)
      _ ≤ 2 * ((n : ℝ) + 1) ^ 4 := by gcongr
  have hε : (decide (n % 2 = 1)).toNat = n % 2 := by
    have h := Erdos1162.degree_from_rank_parity n
    omega
  have he : Erdos1162.subgroupCountBenchmark n =
      (n.factorial : ℝ) * Nat.card (Submodule (ZMod 2) (Fin R → ZMod 2)) *
        ∑ p ∈ Erdos1162.profileFiber R (decide (n % 2 = 1)), Erdos1162.profileWeight p := by
    unfold Erdos1162.subgroupCountBenchmark
    dsimp only [R]
    conv_lhs => rw [← hε, Erdos1162.coeff_profile_series]
  have hfac : (n.factorial : ℝ) ≤ ((n : ℝ) + 2) ^ n :=
    (by exact_mod_cast Nat.factorial_le_pow n : (n.factorial : ℝ) ≤ (n : ℝ) ^ n).trans
      (pow_le_pow_left₀ (by positivity) (by linarith) _)
  have hpoly : 8 * ((n : ℝ) + 1) ^ 5 * (n.factorial : ℝ) ≤ ((n : ℝ) + 2) ^ (n + 8) := by
    calc
      _ ≤ ((n : ℝ) + 2) ^ 3 * ((n : ℝ) + 2) ^ 5 * ((n : ℝ) + 2) ^ n := by
        have htwo : (2 : ℝ) ≤ (n : ℝ) + 2 := le_add_of_nonneg_left (Nat.cast_nonneg n)
        have hconst : (8 : ℝ) ≤ ((n : ℝ) + 2) ^ 3 := by
          simpa only [show (2 : ℝ) ^ 3 = 8 by norm_num] using pow_le_pow_left₀ (by norm_num) htwo 3
        have hbase : ((n : ℝ) + 1) ^ 5 ≤ ((n : ℝ) + 2) ^ 5 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 5
        exact mul_le_mul (mul_le_mul hconst hbase (by positivity) (by positivity))
          hfac (by positivity) (by positivity)
      _ = _ := by rw [← pow_add, ← pow_add, Nat.add_comm n]
  rw [he]
  calc
    _ ≤ ((n.factorial : ℝ) * (4 * ((n : ℝ) + 1) * (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16))) *
        (2 * ((n : ℝ) + 1) ^ 4) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hG (by positivity)) hP
        (Erdos1162.profileWeight_sum_pos _ _).le (by positivity)
    _ = (8 * ((n : ℝ) + 1) ^ 5 * (n.factorial : ℝ)) * (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16) := by ring
    _ ≤ ((n : ℝ) + 2) ^ (n + 8) * (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16) :=
      mul_le_mul_of_nonneg_right hpoly (by positivity)

theorem Conjectures.Erdos.P1162 : (
letI := Classical.propDecidable;
let f (n : ℕ) : ℕ := Nat.card (Subgroup (Equiv.Perm (Fin n)));
∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
  Real.logb 2 (f n : ℝ) ≤ (n : ℝ) ^ 2 / 16 + C * (n : ℝ) * Real.logb 2 (n : ℝ)
) := by
  dsimp only
  let f (n : ℕ) : ℕ := Nat.card (Subgroup (Equiv.Perm (Fin n)))
  have hasym : Tendsto (fun n => (f n : ℝ) / Erdos1162.subgroupCountBenchmark n) atTop (nhds 1) :=
    Erdos1162.direct_subgroup_count_asymptotic
  have hev : ∀ᶠ n : ℕ in atTop, (f n : ℝ) / Erdos1162.subgroupCountBenchmark n < 2 :=
    hasym.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  let C : ℝ := 12 + ∑ k ∈ Finset.range N, max (0 : ℝ) (Real.logb 2 (f k : ℝ))
  have hCpos : 0 < C := by
    have hsum : 0 ≤ ∑ k ∈ Finset.range N, max (0 : ℝ) (Real.logb 2 (f k : ℝ)) :=
      Finset.sum_nonneg fun _ _ => le_max_left _ _
    linarith
  refine ⟨C, hCpos, fun n hn => ?_⟩
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : 1 ≤ Real.logb 2 (n : ℝ) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hnR
  by_cases hlt : n < N
  · have hmem : n ∈ Finset.range N := Finset.mem_range.mpr hlt
    have hterm : Real.logb 2 (f n : ℝ) ≤ ∑ k ∈ Finset.range N, max (0 : ℝ) (Real.logb 2 (f k : ℝ)) :=
      (le_max_right (0 : ℝ) _).trans
        (Finset.single_le_sum (f := fun k => max (0 : ℝ) (Real.logb 2 (f k : ℝ)))
          (fun _ _ => le_max_left 0 _) hmem)
    have hCge : ∑ k ∈ Finset.range N, max (0 : ℝ) (Real.logb 2 (f k : ℝ)) ≤ C := by dsimp [C]; linarith
    have hnlog : (1 : ℝ) ≤ (n : ℝ) * Real.logb 2 (n : ℝ) := by nlinarith
    have hCmul : C ≤ C * ((n : ℝ) * Real.logb 2 (n : ℝ)) := le_mul_of_one_le_right hCpos.le hnlog
    have hsq : (0 : ℝ) ≤ (n : ℝ) ^ 2 / 16 := by positivity
    linarith [hterm.trans (hCge.trans hCmul)]
  · have hge : N ≤ n := Nat.le_of_not_lt hlt
    have hrat : (f n : ℝ) / Erdos1162.subgroupCountBenchmark n < 2 := hN n hge
    have hbm_pos : 0 < Erdos1162.subgroupCountBenchmark n := Erdos1162.subgroupCountBenchmark_pos n
    have hf_le : (f n : ℝ) ≤ 2 * Erdos1162.subgroupCountBenchmark n :=
      (div_le_iff₀ hbm_pos).mp hrat.le
    have hf_pos : (0 : ℝ) < (f n : ℝ) := by
      have hne : Nonempty (Subgroup (Equiv.Perm (Fin n))) := ⟨⊥⟩
      exact_mod_cast Nat.card_pos (α := Subgroup (Equiv.Perm (Fin n)))
    have hbm_le : Erdos1162.subgroupCountBenchmark n ≤
        ((n : ℝ) + 2) ^ (n + 8) * (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16) := benchmark_le_pow_mul n hn
    have hnp2 : (n : ℝ) + 2 ≤ (n : ℝ) ^ 2 := by nlinarith
    have hpow_le : ((n : ℝ) + 2) ^ (n + 8) ≤ (n : ℝ) ^ (10 * n) := by
      calc
        ((n : ℝ) + 2) ^ (n + 8) ≤ ((n : ℝ) ^ 2) ^ (n + 8) :=
          pow_le_pow_left₀ (by positivity) hnp2 _
        _ = (n : ℝ) ^ (2 * (n + 8)) := by rw [← pow_mul]
        _ ≤ (n : ℝ) ^ (10 * n) := by
          apply pow_le_pow_right₀ (by linarith)
          omega
    have h2_le : (2 : ℝ) ≤ (n : ℝ) ^ n := by
      have h1 : (2 : ℝ) ≤ (n : ℝ) := hnR
      calc (2 : ℝ) ≤ (n : ℝ) ^ 1 := by simpa using h1
        _ ≤ (n : ℝ) ^ n := pow_le_pow_right₀ (by linarith) (by omega)
    have hcomb : (f n : ℝ) ≤ (n : ℝ) ^ (11 * n) * (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16) := by
      calc
        (f n : ℝ) ≤ 2 * (((n : ℝ) + 2) ^ (n + 8) * (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16)) :=
          hf_le.trans (mul_le_mul_of_nonneg_left hbm_le (by norm_num))
        _ ≤ (n : ℝ) ^ n * ((n : ℝ) ^ (10 * n) * (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16)) := by
          gcongr
        _ = (n : ℝ) ^ (11 * n) * (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16) := by
          rw [← mul_assoc, ← pow_add, show n + 10 * n = 11 * n by ring]
    have hlog_le : Real.logb 2 (f n : ℝ) ≤
        Real.logb 2 ((n : ℝ) ^ (11 * n) * (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16)) :=
      Real.logb_le_logb_of_le (by norm_num) hf_pos hcomb
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
        Real.logb_rpow (by norm_num) (by norm_num)] at hlog_le
    have h11_le_C : (11 : ℝ) ≤ C := by
      have hsum : 0 ≤ ∑ k ∈ Finset.range N, max (0 : ℝ) (Real.logb 2 (f k : ℝ)) :=
        Finset.sum_nonneg fun _ _ => le_max_left _ _
      dsimp [C]; linarith
    have hmul : (11 : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ) ≤ C * (n : ℝ) * Real.logb 2 (n : ℝ) := by
      have hnn : 0 ≤ (n : ℝ) * Real.logb 2 (n : ℝ) := by positivity
      nlinarith
    have hcast : ((11 * n : ℕ) : ℝ) * Real.logb 2 (n : ℝ) = 11 * (n : ℝ) * Real.logb 2 (n : ℝ) := by
      push_cast; ring
    linarith
