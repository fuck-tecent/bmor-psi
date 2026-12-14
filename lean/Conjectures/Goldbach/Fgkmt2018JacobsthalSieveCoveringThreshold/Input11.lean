import Conjectures.Goldbach.Fgkmt2018JacobsthalSieveCoveringThreshold.Reduce1
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.NumberTheory.SumPrimeReciprocals

/- Adapted for Goldbach Proofs from the Open Math Agents proof of Erdos 687, FGKMT variant. Apache-2.0. See provenance in the entry module. -/

namespace FgkmtInput11
  
section KonMertensSection
open scoped ArithmeticFunction.omega ArithmeticFunction.vonMangoldt Classical
open Finset Filter Real
namespace KonMertens

private noncomputable def stirF (k : ℕ) : ℝ :=
  (k : ℝ) * Real.log (k : ℝ) - (k : ℝ)

private lemma stirF_step_lower (k : ℕ) (hk : 1 ≤ k) :
    stirF k - stirF (k - 1) ≤ Real.log (k : ℝ) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp [stirF]
  · have hk1 : (1 : ℝ) ≤ (k - 1 : ℕ) := by exact_mod_cast (show 1 ≤ k - 1 by omega)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by positivity
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hlog : Real.log ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) ≤ (k : ℝ) / ((k - 1 : ℕ) : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hk_pos hkm1_pos)
    have hmul : ((k - 1 : ℕ) : ℝ) * Real.log ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_left hlog hkm1_pos.le
      have h2 : ((k - 1 : ℕ) : ℝ) * ((k : ℝ) / ((k - 1 : ℕ) : ℝ) - 1) = 1 := by
        field_simp [hkm1_pos.ne']
        linarith [hcast]
      linarith
    rw [Real.log_div hk_pos.ne' hkm1_pos.ne'] at hmul
    unfold stirF
    rw [hcast] at hmul ⊢
    linarith

private lemma stirF_step_upper (k : ℕ) (hk : 1 ≤ k) :
    Real.log (k : ℝ) ≤ stirF (k + 1) - stirF k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hkp1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hlog : Real.log ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤ (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hk_pos hkp1_pos)
  have hmul : ((k + 1 : ℕ) : ℝ) * Real.log ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤ -1 := by
    have h1 := mul_le_mul_of_nonneg_left hlog hkp1_pos.le
    have h2 : ((k + 1 : ℕ) : ℝ) * ((k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1) = -1 := by
      field_simp [hkp1_pos.ne']
      push_cast
      ring
    linarith
  rw [Real.log_div hk_pos.ne' hkp1_pos.ne'] at hmul
  unfold stirF
  push_cast at hmul ⊢
  linarith

private lemma sum_log_bounds (N : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) * Real.log (N : ℝ) - (N : ℝ) ≤ ∑ n ∈ Icc 1 N, Real.log (n : ℝ) ∧
    ∑ n ∈ Icc 1 N, Real.log (n : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) - (N : ℝ) + Real.log (N : ℝ) + 2 := by
  have hlow : ∑ n ∈ Icc 1 N, (stirF n - stirF (n - 1)) ≤ ∑ n ∈ Icc 1 N, Real.log (n : ℝ) :=
    Finset.sum_le_sum fun k hk => stirF_step_lower k (Finset.mem_Icc.mp hk).1
  have hhigh : ∑ n ∈ Icc 1 N, Real.log (n : ℝ) ≤ ∑ n ∈ Icc 1 N, (stirF (n + 1) - stirF n) :=
    Finset.sum_le_sum fun k hk => stirF_step_upper k (Finset.mem_Icc.mp hk).1
  have htel1_all : ∀ M : ℕ, ∑ n ∈ Icc 1 M, (stirF n - stirF (n - 1)) = stirF M - stirF 0 := by
    intro M
    induction M with
    | zero => simp
    | succ m ih =>
      have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
      simp only [Nat.add_sub_cancel]; ring
  have htel2_all : ∀ M : ℕ, ∑ n ∈ Icc 1 M, (stirF (n + 1) - stirF n) = stirF (M + 1) - stirF 1 := by
    intro M
    induction M with
    | zero => simp
    | succ m ih =>
      have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
      ring
  have htel1 := htel1_all N
  have htel2 := htel2_all N
  have hF0 : stirF 0 = 0 := by simp [stirF]
  have hF1 : stirF 1 = -1 := by simp [stirF]
  constructor
  · rw [htel1, hF0, sub_zero] at hlow
    exact hlow
  · rw [htel2, hF1] at hhigh
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hlog_step : Real.log ((N : ℝ) + 1) - Real.log (N : ℝ) ≤ 1 / (N : ℝ) := by
      rw [← Real.log_div (by positivity) hN_pos.ne']
      have := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (N : ℝ) + 1) hN_pos)
      have hdiv : ((N : ℝ) + 1) / (N : ℝ) - 1 = 1 / (N : ℝ) := by field_simp [hN_pos.ne']; ring
      linarith
    have hN_mul : (N : ℝ) * (Real.log ((N : ℝ) + 1) - Real.log (N : ℝ)) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hlog_step hN_pos.le
      rwa [mul_one_div_cancel hN_pos.ne'] at this
    have h1N : (1 : ℝ) / (N : ℝ) ≤ 1 := by
      rw [div_le_one hN_pos]; exact_mod_cast hN
    unfold stirF at hhigh
    push_cast at hhigh
    nlinarith

private lemma sum_log_eq_sum_vonMangoldt_mul_div (N : ℕ) :
    ∑ n ∈ Icc 1 N, Real.log (n : ℝ) = ∑ d ∈ Icc 1 N, Λ d * ((N / d : ℕ) : ℝ) := by
  have h1 : ∑ n ∈ Icc 1 N, Real.log (n : ℝ) =
      ∑ n ∈ Icc 1 N, ∑ d ∈ Icc 1 N, if d ∣ n then Λ d else 0 := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn_pos : 0 < n := (Finset.mem_Icc.mp hn).1
    have hn_le : n ≤ N := (Finset.mem_Icc.mp hn).2
    rw [← ArithmeticFunction.vonMangoldt_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hdn, -⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdn hn_pos, le_trans (Nat.le_of_dvd hn_pos hdn) hn_le⟩, hdn⟩
    · rintro ⟨-, hdn⟩
      exact ⟨hdn, hn_pos.ne'⟩
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  norm_cast
  have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
  have hcard : ((Icc 1 N).filter (fun n => d ∣ n)).card = N / d := by
    have hbij : ((Icc 1 N).filter (fun n => d ∣ n)) = (Icc 1 (N / d)).image (fun k => d * k) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hn1, hnN⟩, k, rfl⟩
        refine ⟨k, ⟨?_, ?_⟩, rfl⟩
        · by_contra hk0; push Not at hk0; interval_cases k; simp at hn1
        · exact (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm]; exact hnN)
      · rintro ⟨k, ⟨hk1, hkdiv⟩, rfl⟩
        exact ⟨⟨Nat.mul_pos hd_pos hk1, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd_pos).mp hkdiv⟩,
          dvd_mul_right d k⟩
    rw [hbij, Finset.card_image_of_injective _ (mul_right_injective₀ hd_pos.ne'), Nat.card_Icc]
    exact Nat.add_sub_cancel (N / d) 1
  exact hcard

private lemma mertens_first_vonMangoldt (N : ℕ) (hN : 1 ≤ N) :
    |∑ d ∈ Icc 1 N, Λ d / (d : ℝ) - Real.log (N : ℝ)| ≤ 12 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hsum := sum_log_eq_sum_vonMangoldt_mul_div N
  have hbounds := sum_log_bounds N hN
  have hpsi : ∑ d ∈ Icc 1 N, Λ d ≤ (Real.log 4 + 4) * (N : ℝ) := by
    have hEq : ∑ d ∈ Icc 1 N, Λ d = Chebyshev.psi (N : ℝ) := by
      rw [Chebyshev.psi, Nat.floor_natCast]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext d; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [hEq]
    exact Chebyshev.psi_le_const_mul_self hN_pos.le
  have hlog4 : Real.log 4 ≤ 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, Real.log_pow]
    push_cast
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    linarith
  have hupper : ∑ d ∈ Icc 1 N, Λ d * ((N / d : ℕ) : ℝ) ≤
      (N : ℝ) * ∑ d ∈ Icc 1 N, Λ d / (d : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd_pos : (0 : ℝ) < (d : ℝ) := by
      have := (Finset.mem_Icc.mp hd).1; positivity
    have hdiv_le : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hd_pos]
      exact_mod_cast Nat.div_mul_le_self N d
    have hΛ : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
    calc Λ d * ((N / d : ℕ) : ℝ) ≤ Λ d * ((N : ℝ) / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiv_le hΛ
      _ = (N : ℝ) * (Λ d / (d : ℝ)) := by ring
  have hlower : (N : ℝ) * ∑ d ∈ Icc 1 N, Λ d / (d : ℝ) - ∑ d ∈ Icc 1 N, Λ d ≤
      ∑ d ∈ Icc 1 N, Λ d * ((N / d : ℕ) : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd_pos : (0 : ℝ) < (d : ℝ) := by
      have := (Finset.mem_Icc.mp hd).1; positivity
    have hdiv_ge : (N : ℝ) / (d : ℝ) - 1 ≤ ((N / d : ℕ) : ℝ) := by
      have h1 : N < (N / d + 1) * d := by
        have := Nat.div_add_mod N d
        have hmod : N % d < d := Nat.mod_lt N (Finset.mem_Icc.mp hd).1
        nlinarith
      have h2 : (N : ℝ) < (((N / d : ℕ) : ℝ) + 1) * (d : ℝ) := by exact_mod_cast h1
      have h3 : (N : ℝ) / (d : ℝ) < ((N / d : ℕ) : ℝ) + 1 := (div_lt_iff₀ hd_pos).mpr h2
      linarith
    have hΛ : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
    calc (N : ℝ) * (Λ d / (d : ℝ)) - Λ d = Λ d * ((N : ℝ) / (d : ℝ) - 1) := by ring
      _ ≤ Λ d * ((N / d : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hdiv_ge hΛ
  have hlogN_le : Real.log (N : ℝ) ≤ (N : ℝ) := by
    have := Real.log_le_sub_one_of_pos hN_pos; linarith
  have h1 : (N : ℝ) * Real.log (N : ℝ) - (N : ℝ) ≤ (N : ℝ) * ∑ d ∈ Icc 1 N, Λ d / (d : ℝ) := by
    linarith [hbounds.1, hsum, hupper]
  have h2 : (N : ℝ) * ∑ d ∈ Icc 1 N, Λ d / (d : ℝ) ≤
      (N : ℝ) * Real.log (N : ℝ) + 10 * (N : ℝ) := by
    have h2N : (2 : ℝ) ≤ 2 * (N : ℝ) := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    nlinarith [hbounds.2, hsum, hlower, hpsi, hlog4, hlogN_le, h2N]
  rw [abs_le]
  constructor
  · have : (N : ℝ) * (-12) ≤ (N : ℝ) * (∑ d ∈ Icc 1 N, Λ d / (d : ℝ) - Real.log (N : ℝ)) := by
      nlinarith
    exact le_of_mul_le_mul_left this hN_pos
  · have : (N : ℝ) * (∑ d ∈ Icc 1 N, Λ d / (d : ℝ) - Real.log (N : ℝ)) ≤ (N : ℝ) * 12 := by
      nlinarith
    exact le_of_mul_le_mul_left this hN_pos

private lemma sum_vonMangoldt_not_prime_div_le (N : ℕ) :
    ∑ d ∈ (Icc 1 N).filter (fun d => ¬d.Prime), Λ d / (d : ℝ) ≤ 40 := by
  have hcov : (Icc 1 N).filter (fun d => ¬d.Prime) ⊆
      (Finset.range (N + 1)).biUnion fun k =>
        (Ico (2 ^ k) (2 ^ (k + 1))).filter (fun d => ¬d.Prime) := by
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_Icc] at hd
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_Ico]
    refine ⟨Nat.log 2 d, ?_, ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) d⟩, hd.2⟩
    have hlt : Nat.log 2 d < d := Nat.log_lt_self 2 (by omega)
    omega
  have hdisj : Set.PairwiseDisjoint (Finset.range (N + 1) : Set ℕ) fun k =>
      (Ico (2 ^ k) (2 ^ (k + 1))).filter (fun d => ¬d.Prime) := by
    intro a _ b _ hab
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro d hda hdb
    simp only [Finset.mem_filter, Finset.mem_Ico] at hda hdb
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · have : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hlt
      omega
    · have : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) hlt
      omega
  have h1 : ∑ d ∈ (Icc 1 N).filter (fun d => ¬d.Prime), Λ d / (d : ℝ) ≤
      ∑ k ∈ Finset.range (N + 1),
        ∑ d ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter (fun d => ¬d.Prime), Λ d / (d : ℝ) := by
    rw [← Finset.sum_biUnion hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hcov fun d _ _ =>
      div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg d)
  have hstep : ∀ k : ℕ,
      ∑ d ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter (fun d => ¬d.Prime), Λ d / (d : ℝ) ≤
        2 * Real.sqrt 2 * ((k + 1 : ℝ) * (Real.sqrt 2)⁻¹ ^ k) := by
    intro k
    have hpow_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
    have hle_div : ∑ d ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter (fun d => ¬d.Prime), Λ d / (d : ℝ) ≤
        (∑ d ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter (fun d => ¬d.Prime), Λ d) / ((2 ^ k : ℕ) : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun d hd => ?_
      have hd_ge : 2 ^ k ≤ d := (Finset.mem_Ico.mp (Finset.mem_filter.mp hd).1).1
      exact div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg hpow_pos (by exact_mod_cast hd_ge)
    have hsub_psi : ∑ d ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter (fun d => ¬d.Prime), Λ d ≤
        Chebyshev.psi ((2 ^ (k + 1) : ℕ) : ℝ) - Chebyshev.theta ((2 ^ (k + 1) : ℕ) : ℝ) := by
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
      intro d hd
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ioc] at hd ⊢
      have h2k : 0 < 2 ^ k := Nat.two_pow_pos k
      exact ⟨⟨by omega, le_of_lt hd.1.2⟩, hd.2⟩
    have hdiff := Chebyshev.psi_sub_theta_le (x := ((2 ^ (k + 1) : ℕ) : ℝ)) (by
      have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
      exact_mod_cast this)
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have hsqrt_pow_aux : ∀ j : ℕ, Real.sqrt ((2 : ℝ) ^ j) = (Real.sqrt 2) ^ j := by
      intro j
      induction j with
      | zero => simp
      | succ m ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
    have hsqrt_pow : Real.sqrt ((2 ^ (k + 1) : ℕ) : ℝ) = Real.sqrt 2 * (Real.sqrt 2) ^ k := by
      rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ', Real.sqrt_mul (by norm_num), hsqrt_pow_aux]
    have hpow2 : ((2 ^ k : ℕ) : ℝ) = (Real.sqrt 2) ^ k * (Real.sqrt 2) ^ k := by
      rw [← mul_pow, Real.mul_self_sqrt (by norm_num)]; norm_cast
    have hlog_pow : Real.log ((2 ^ (k + 1) : ℕ) : ℝ) ≤ (k + 1 : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      push_cast
      nlinarith
    have hnum : 2 * Real.sqrt ((2 ^ (k + 1) : ℕ) : ℝ) * Real.log ((2 ^ (k + 1) : ℕ) : ℝ) ≤
        2 * Real.sqrt 2 * (Real.sqrt 2) ^ k * (k + 1 : ℝ) := by
      rw [hsqrt_pow]
      have hpos1 : 0 ≤ 2 * (Real.sqrt 2 * (Real.sqrt 2) ^ k) := by positivity
      nlinarith
    calc ∑ d ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter (fun d => ¬d.Prime), Λ d / (d : ℝ)
        ≤ (2 * Real.sqrt ((2 ^ (k + 1) : ℕ) : ℝ) * Real.log ((2 ^ (k + 1) : ℕ) : ℝ)) /
            ((2 ^ k : ℕ) : ℝ) := by
          exact le_trans hle_div (div_le_div_of_nonneg_right (le_trans hsub_psi hdiff) hpow_pos.le)
      _ ≤ (2 * Real.sqrt 2 * (Real.sqrt 2) ^ k * (k + 1 : ℝ)) / ((2 ^ k : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hnum hpow_pos.le
      _ = 2 * Real.sqrt 2 * ((k + 1 : ℝ) * (Real.sqrt 2)⁻¹ ^ k) := by
          rw [hpow2, inv_pow]
          have hs_ne : (Real.sqrt 2) ^ k ≠ 0 := by positivity
          field_simp [hs_ne]
  set r : ℝ := (Real.sqrt 2)⁻¹
  have hs2_gt : (7 : ℝ) / 5 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs2_lt : Real.sqrt 2 < (3 : ℝ) / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 5 / 7 := by
    rw [show r = (Real.sqrt 2)⁻¹ from rfl, inv_lt_comm₀ (by positivity) (by norm_num)]
    linarith
  have h1mr_ge : (2 : ℝ) / 7 < 1 - r := by linarith
  have h1mr_pos : 0 < 1 - r := by linarith
  have hident : ∀ M : ℕ, (1 - r) * ∑ k ∈ Finset.range M, ((k + 1 : ℝ) * r ^ k) =
      (∑ k ∈ Finset.range M, r ^ k) - (M : ℝ) * r ^ M := by
    intro M
    induction M with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih]
      push_cast
      rw [pow_succ]
      ring
  have hgeom0 : ∀ M : ℕ, (1 - r) * ∑ k ∈ Finset.range M, r ^ k = 1 - r ^ M := by
    intro M
    induction M with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hgeom : ∑ k ∈ Finset.range (N + 1), ((k + 1 : ℝ) * r ^ k) ≤ 1 / (1 - r) ^ 2 := by
    rw [le_div_iff₀ (pow_pos h1mr_pos 2)]
    have hA : (1 - r) * ∑ k ∈ Finset.range (N + 1), ((k + 1 : ℝ) * r ^ k) ≤
        ∑ k ∈ Finset.range (N + 1), r ^ k := by
      rw [hident]
      have : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * r ^ (N + 1) := by positivity
      linarith
    have hB : (1 - r) * ∑ k ∈ Finset.range (N + 1), r ^ k ≤ 1 := by
      rw [hgeom0]
      have : (0 : ℝ) ≤ r ^ (N + 1) := by positivity
      linarith
    have hmul := mul_le_mul_of_nonneg_left hA h1mr_pos.le
    calc (∑ k ∈ Finset.range (N + 1), ((k + 1 : ℝ) * r ^ k)) * (1 - r) ^ 2
        = (1 - r) * ((1 - r) * ∑ k ∈ Finset.range (N + 1), ((k + 1 : ℝ) * r ^ k)) := by ring
      _ ≤ (1 - r) * ∑ k ∈ Finset.range (N + 1), r ^ k := hmul
      _ ≤ 1 := hB
  have hsum_step : ∑ k ∈ Finset.range (N + 1),
      ∑ d ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter (fun d => ¬d.Prime), Λ d / (d : ℝ) ≤
      2 * Real.sqrt 2 * (1 / (1 - r) ^ 2) := by
    calc _ ≤ ∑ k ∈ Finset.range (N + 1), (2 * Real.sqrt 2 * ((k + 1 : ℝ) * r ^ k)) :=
            Finset.sum_le_sum fun k _ => hstep k
      _ = 2 * Real.sqrt 2 * ∑ k ∈ Finset.range (N + 1), ((k + 1 : ℝ) * r ^ k) := by
            rw [Finset.mul_sum]
      _ ≤ 2 * Real.sqrt 2 * (1 / (1 - r) ^ 2) :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
  have hfinal : 2 * Real.sqrt 2 * (1 / (1 - r) ^ 2) ≤ 40 := by
    have hsq : (4 : ℝ) / 49 ≤ (1 - r) ^ 2 := by nlinarith
    have hinv : 1 / (1 - r) ^ 2 ≤ 49 / 4 := by
      rw [div_le_iff₀ (pow_pos h1mr_pos 2)]
      nlinarith
    nlinarith
  exact le_trans (le_trans h1 hsum_step) hfinal

lemma mertens_first_nat (N : ℕ) (hN : 1 ≤ N) :
    |∑ p ∈ (Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) - Real.log (N : ℝ)| ≤ 52 := by
  have hsplit : ∑ d ∈ Icc 1 N, Λ d / (d : ℝ) =
      (∑ p ∈ (Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) +
      (∑ d ∈ (Icc 1 N).filter (fun d => ¬d.Prime), Λ d / (d : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Icc 1 N) Nat.Prime (fun d => Λ d / (d : ℝ))]
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
  have h1 := mertens_first_vonMangoldt N hN
  have h2 := sum_vonMangoldt_not_prime_div_le N
  have h3 : 0 ≤ ∑ d ∈ (Icc 1 N).filter (fun d => ¬d.Prime), Λ d / (d : ℝ) :=
    Finset.sum_nonneg fun d _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg d)
  rw [hsplit] at h1
  rw [abs_le] at h1 ⊢
  constructor <;> linarith

lemma mertens_second_Ioc_nat {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    |∑ p ∈ (Ioc a b).filter Nat.Prime, (1 : ℝ) / (p : ℝ) -
      Real.log (Real.log (b : ℝ) / Real.log (a : ℝ))| ≤ 160 / Real.log (a : ℝ) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have hloga_pos : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [div_self hloga_pos.ne']
    positivity
  
  let A : ℕ → ℝ := fun n => ∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)
  let R : ℕ → ℝ := fun n => A n - Real.log (n : ℝ)
  have hR : ∀ n : ℕ, 1 ≤ n → |R n| ≤ 52 := fun n hn => mertens_first_nat n hn
  have hdiff : ∀ n : ℕ, 2 ≤ n →
      (if n.Prime then (1 : ℝ) / (n : ℝ) else 0) = (A n - A (n - 1)) / Real.log (n : ℝ) := by
    intro n hn
    have hlogn_ne : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
    have hIcc : Icc 1 n = insert n (Icc 1 (n - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : n ∉ Icc 1 (n - 1) := by simp only [Finset.mem_Icc]; omega
    have hAdiff : A n - A (n - 1) = if n.Prime then Real.log (n : ℝ) / (n : ℝ) else 0 := by
      simp only [A, hIcc]
      by_cases hp : n.Prime
      · rw [Finset.filter_insert, ite_eq_left hp, Finset.sum_insert]
        · simp [hp]
        · intro h; exact hnotmem (Finset.mem_filter.mp h).1
      · rw [Finset.filter_insert, ite_eq_right hp]
        simp [hp]
    rw [hAdiff]
    split_ifs with hp
    · field_simp [hlogn_ne]
    · simp
  have hsum_eq : ∑ p ∈ (Ioc a b).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
      ∑ n ∈ Icc (a + 1) b, (A n - A (n - 1)) / Real.log (n : ℝ) := by
    rw [Finset.sum_filter]
    have hIoc : Ioc a b = Icc (a + 1) b := by ext k; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
    rw [hIoc]
    refine Finset.sum_congr rfl fun n hn => ?_
    exact hdiff n (by have := (Finset.mem_Icc.mp hn).1; omega)
  
  have habel_all : ∀ m : ℕ,
      ∑ n ∈ Icc (a + 1) (a + 1 + m), (A n - A (n - 1)) / Real.log (n : ℝ) =
      A (a + 1 + m) / Real.log ((a + 1 + m : ℕ) : ℝ) - A a / Real.log ((a + 1 : ℕ) : ℝ) +
      ∑ n ∈ Icc (a + 1) (a + m), A n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
    intro m
    induction m with
    | zero =>
      simp only [add_zero, Icc_self, sum_singleton, Nat.add_sub_cancel]
      have hIcc_empty : Icc (a + 1) a = ∅ := by ext k; simp only [mem_Icc, notMem_empty, iff_false]; omega
      rw [hIcc_empty, sum_empty, add_zero]
      ring
    | succ m ih =>
      have h1 : Icc (a + 1) (a + 1 + (m + 1)) = insert (a + 1 + (m + 1)) (Icc (a + 1) (a + 1 + m)) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      have h2 : Icc (a + 1) (a + (m + 1)) = insert (a + 1 + m) (Icc (a + 1) (a + m)) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp only [mem_Icc]; omega), ih]
      rw [h2, Finset.sum_insert (by simp only [mem_Icc]; omega)]
      have hsub1 : a + 1 + (m + 1) - 1 = a + 1 + m := by omega
      have hadd1 : a + 1 + m + 1 = a + 1 + (m + 1) := by omega
      rw [hsub1, hadd1]
      ring
  have habel : ∑ n ∈ Icc (a + 1) b, (A n - A (n - 1)) / Real.log (n : ℝ) =
      A b / Real.log (b : ℝ) - A a / Real.log ((a + 1 : ℕ) : ℝ) +
      ∑ n ∈ Icc (a + 1) (b - 1), A n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
    have hm := habel_all (b - (a + 1))
    have hbm : a + 1 + (b - (a + 1)) = b := by omega
    have hbm1 : a + (b - (a + 1)) = b - 1 := by omega
    rwa [hbm, hbm1] at hm
  
  have hA_eq : ∀ n, A n = Real.log (n : ℝ) + R n := fun n => by simp [R]
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hlogap1_pos : 0 < Real.log ((a + 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a + 1))
  have hstep_pos : ∀ n ∈ Icc (a + 1) (b - 1),
      0 ≤ 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) := by
    intro n hn
    have hn2 : 2 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
    have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hle : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (by omega : n ≤ n + 1))
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hln hle)
  
  have htel_inv_all : ∀ m : ℕ, ∑ n ∈ Icc (a + 1) (a + m),
      (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) =
      1 / Real.log ((a + 1 : ℕ) : ℝ) - 1 / Real.log ((a + 1 + m : ℕ) : ℝ) := by
    intro m
    induction m with
    | zero =>
      have : Icc (a + 1) (a + 0) = ∅ := by ext k; simp only [mem_Icc, notMem_empty, iff_false]; omega
      rw [this, sum_empty]; simp
    | succ m ih =>
      have h2 : Icc (a + 1) (a + (m + 1)) = insert (a + 1 + m) (Icc (a + 1) (a + m)) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      rw [h2, Finset.sum_insert (by simp only [mem_Icc]; omega), ih]
      have hadd1 : a + 1 + m + 1 = a + 1 + (m + 1) := by omega
      rw [hadd1]; ring
  have htel_inv : ∑ n ∈ Icc (a + 1) (b - 1),
      (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) =
      1 / Real.log ((a + 1 : ℕ) : ℝ) - 1 / Real.log (b : ℝ) := by
    have hm := htel_inv_all (b - (a + 1))
    have hbm : a + 1 + (b - (a + 1)) = b := by omega
    have hbm1 : a + (b - (a + 1)) = b - 1 := by omega
    rwa [hbm, hbm1] at hm
  
  have htel_ll_all : ∀ m : ℕ, ∑ n ∈ Icc (a + 1) (a + m),
      (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))) =
      Real.log (Real.log ((a + 1 + m : ℕ) : ℝ)) - Real.log (Real.log ((a + 1 : ℕ) : ℝ)) := by
    intro m
    induction m with
    | zero =>
      have : Icc (a + 1) (a + 0) = ∅ := by ext k; simp only [mem_Icc, notMem_empty, iff_false]; omega
      rw [this, sum_empty]; simp
    | succ m ih =>
      have h2 : Icc (a + 1) (a + (m + 1)) = insert (a + 1 + m) (Icc (a + 1) (a + m)) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      rw [h2, Finset.sum_insert (by simp only [mem_Icc]; omega), ih]
      have hadd1 : a + 1 + m + 1 = a + 1 + (m + 1) := by omega
      rw [hadd1]; ring
  have htel_ll : ∑ n ∈ Icc (a + 1) (b - 1),
      (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))) =
      Real.log (Real.log (b : ℝ)) - Real.log (Real.log ((a + 1 : ℕ) : ℝ)) := by
    have hm := htel_ll_all (b - (a + 1))
    have hbm : a + 1 + (b - (a + 1)) = b := by omega
    have hbm1 : a + (b - (a + 1)) = b - 1 := by omega
    rwa [hbm, hbm1] at hm
  
  have hterm_cmp : ∀ n ∈ Icc (a + 1) (b - 1),
      |Real.log (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) -
        (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)))| ≤
      1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) := by
    intro n hn
    have hn2 : 2 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
    have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hln1_pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))
    have hln_le : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (by omega : n ≤ n + 1))
    
    have hlow : 1 - Real.log (n : ℝ) / Real.log ((n + 1 : ℕ) : ℝ) ≤
        Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)) := by
      rw [← Real.log_div hln1_pos.ne' hln_pos.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos hln_pos hln1_pos)
      rw [Real.log_div hln_pos.ne' hln1_pos.ne'] at h1
      rw [Real.log_div hln1_pos.ne' hln_pos.ne']
      linarith
    have hhigh : Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)) ≤
        Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ) - 1 := by
      rw [← Real.log_div hln1_pos.ne' hln_pos.ne']
      exact Real.log_le_sub_one_of_pos (div_pos hln1_pos hln_pos)
    have hLHS : Real.log (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) =
        1 - Real.log (n : ℝ) / Real.log ((n + 1 : ℕ) : ℝ) := by
      field_simp [hln_pos.ne', hln1_pos.ne']
    have hgap_log : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 := by
      rw [← Real.log_div (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0) (by positivity : (n : ℝ) ≠ 0)]
      have h1 := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)) (by positivity : (0 : ℝ) < (n : ℝ)))
      have h2 : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 ≤ 1 := by
        rw [sub_le_iff_le_add, div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ))]
        push_cast; linarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn2]
      linarith
    have hdiff_bound : (Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ) - 1) -
        (1 - Real.log (n : ℝ) / Real.log ((n + 1 : ℕ) : ℝ)) ≤
        1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) := by
      have hid : (Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ) - 1) -
          (1 - Real.log (n : ℝ) / Real.log ((n + 1 : ℕ) : ℝ)) =
          (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) *
            (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
        field_simp [hln_pos.ne', hln1_pos.ne']
      rw [hid]
      have hnonneg : 0 ≤ 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) :=
        sub_nonneg.mpr (one_div_le_one_div_of_le hln_pos hln_le)
      nlinarith
    rw [hLHS, abs_le]
    constructor <;> linarith
  
  have hlog_step_a : Real.log ((a + 1 : ℕ) : ℝ) - Real.log (a : ℝ) ≤ 1 := by
    rw [← Real.log_div (by positivity : ((a + 1 : ℕ) : ℝ) ≠ 0) ha_pos.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < ((a + 1 : ℕ) : ℝ)) ha_pos)
    have h2 : ((a + 1 : ℕ) : ℝ) / (a : ℝ) - 1 ≤ 1 := by
      rw [sub_le_iff_le_add, div_le_iff₀ ha_pos]
      push_cast; linarith [show (2 : ℝ) ≤ (a : ℝ) by exact_mod_cast ha]
    linarith
  have hll_a : 0 ≤ Real.log (Real.log ((a + 1 : ℕ) : ℝ)) - Real.log (Real.log (a : ℝ)) ∧
      Real.log (Real.log ((a + 1 : ℕ) : ℝ)) - Real.log (Real.log (a : ℝ)) ≤ 1 / Real.log (a : ℝ) := by
    have hle : Real.log (a : ℝ) ≤ Real.log ((a + 1 : ℕ) : ℝ) :=
      Real.log_le_log ha_pos (by exact_mod_cast (by omega : a ≤ a + 1))
    constructor
    · exact sub_nonneg.mpr (Real.log_le_log hloga_pos hle)
    · rw [← Real.log_div hlogap1_pos.ne' hloga_pos.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos hlogap1_pos hloga_pos)
      have h2 : Real.log ((a + 1 : ℕ) : ℝ) / Real.log (a : ℝ) - 1 =
          (Real.log ((a + 1 : ℕ) : ℝ) - Real.log (a : ℝ)) / Real.log (a : ℝ) := by
        field_simp [hloga_pos.ne']
      rw [h2] at h1
      exact le_trans h1 (div_le_div_of_nonneg_right hlog_step_a hloga_pos.le)
  have hbd_a : 0 ≤ 1 - Real.log (a : ℝ) / Real.log ((a + 1 : ℕ) : ℝ) ∧
      1 - Real.log (a : ℝ) / Real.log ((a + 1 : ℕ) : ℝ) ≤ 1 / Real.log (a : ℝ) := by
    have hle : Real.log (a : ℝ) ≤ Real.log ((a + 1 : ℕ) : ℝ) :=
      Real.log_le_log ha_pos (by exact_mod_cast (by omega : a ≤ a + 1))
    constructor
    · rw [sub_nonneg, div_le_one hlogap1_pos]; exact hle
    · have h1 : 1 - Real.log (a : ℝ) / Real.log ((a + 1 : ℕ) : ℝ) =
          (Real.log ((a + 1 : ℕ) : ℝ) - Real.log (a : ℝ)) / Real.log ((a + 1 : ℕ) : ℝ) := by
        field_simp [hlogap1_pos.ne']
      rw [h1]
      calc (Real.log ((a + 1 : ℕ) : ℝ) - Real.log (a : ℝ)) / Real.log ((a + 1 : ℕ) : ℝ)
          ≤ 1 / Real.log ((a + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right hlog_step_a hlogap1_pos.le
        _ ≤ 1 / Real.log (a : ℝ) := one_div_le_one_div_of_le hloga_pos hle
  
  have hlog_div : Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) =
      Real.log (Real.log (b : ℝ)) - Real.log (Real.log (a : ℝ)) :=
    Real.log_div hlogb_pos.ne' hloga_pos.ne'
  rw [hsum_eq, habel, hlog_div]
  have hdecomp :
      A b / Real.log (b : ℝ) - A a / Real.log ((a + 1 : ℕ) : ℝ) +
        (∑ n ∈ Icc (a + 1) (b - 1), A n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) -
        (Real.log (Real.log (b : ℝ)) - Real.log (Real.log (a : ℝ))) =
      (R b / Real.log (b : ℝ) - R a / Real.log ((a + 1 : ℕ) : ℝ) +
        ∑ n ∈ Icc (a + 1) (b - 1), R n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) +
      ((1 - Real.log (a : ℝ) / Real.log ((a + 1 : ℕ) : ℝ)) -
        (Real.log (Real.log ((a + 1 : ℕ) : ℝ)) - Real.log (Real.log (a : ℝ)))) +
      ∑ n ∈ Icc (a + 1) (b - 1),
        (Real.log (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) -
          (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)))) := by
    have hsplit_sum : ∑ n ∈ Icc (a + 1) (b - 1), A n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) =
        (∑ n ∈ Icc (a + 1) (b - 1), Real.log (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) +
        (∑ n ∈ Icc (a + 1) (b - 1), R n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [hA_eq n]; ring
    rw [hsplit_sum, Finset.sum_sub_distrib, htel_ll, hA_eq b, hA_eq a]
    have hbb : (Real.log (b : ℝ) + R b) / Real.log (b : ℝ) = 1 + R b / Real.log (b : ℝ) := by
      field_simp [hlogb_pos.ne']
    have haa : (Real.log (a : ℝ) + R a) / Real.log ((a + 1 : ℕ) : ℝ) =
        Real.log (a : ℝ) / Real.log ((a + 1 : ℕ) : ℝ) + R a / Real.log ((a + 1 : ℕ) : ℝ) := by
      ring
    rw [hbb, haa]; ring
  rw [hdecomp]
  have hinv_le : 1 / Real.log (b : ℝ) ≤ 1 / Real.log (a : ℝ) :=
    one_div_le_one_div_of_le hloga_pos (Real.log_le_log ha_pos (by exact_mod_cast hab))
  have hinv_ap1_le : 1 / Real.log ((a + 1 : ℕ) : ℝ) ≤ 1 / Real.log (a : ℝ) :=
    one_div_le_one_div_of_le hloga_pos (Real.log_le_log ha_pos (by exact_mod_cast (by omega : a ≤ a + 1)))
  have hR_sum : |∑ n ∈ Icc (a + 1) (b - 1),
      R n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))| ≤
      52 / Real.log (a : ℝ) := by
    calc _ ≤ ∑ n ∈ Icc (a + 1) (b - 1),
              |R n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Icc (a + 1) (b - 1),
              52 * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun n hn => ?_
            rw [abs_mul, abs_of_nonneg (hstep_pos n hn)]
            exact mul_le_mul_of_nonneg_right (hR n (by have := (Finset.mem_Icc.mp hn).1; omega)) (hstep_pos n hn)
      _ = 52 * (1 / Real.log ((a + 1 : ℕ) : ℝ) - 1 / Real.log (b : ℝ)) := by
            rw [← Finset.mul_sum, htel_inv]
      _ ≤ 52 / Real.log (a : ℝ) := by
            have : 0 ≤ 1 / Real.log (b : ℝ) := by positivity
            linarith [show 52 * (1 / Real.log ((a + 1 : ℕ) : ℝ)) ≤ 52 * (1 / Real.log (a : ℝ)) by linarith,
                      show 52 * (1 / Real.log (a : ℝ)) = 52 / Real.log (a : ℝ) by ring]
  have hmain_sum : |∑ n ∈ Icc (a + 1) (b - 1),
      (Real.log (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) -
        (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))))| ≤
      1 / Real.log (a : ℝ) := by
    calc _ ≤ ∑ n ∈ Icc (a + 1) (b - 1),
              |Real.log (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) -
                (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Icc (a + 1) (b - 1),
              (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum hterm_cmp
      _ = 1 / Real.log ((a + 1 : ℕ) : ℝ) - 1 / Real.log (b : ℝ) := htel_inv
      _ ≤ 1 / Real.log (a : ℝ) := by
            have : 0 ≤ 1 / Real.log (b : ℝ) := by positivity
            linarith
  have hRb : |R b / Real.log (b : ℝ)| ≤ 52 / Real.log (a : ℝ) := by
    rw [abs_div, abs_of_pos hlogb_pos]
    calc |R b| / Real.log (b : ℝ) ≤ 52 / Real.log (b : ℝ) :=
          div_le_div_of_nonneg_right (hR b (by omega)) hlogb_pos.le
      _ ≤ 52 / Real.log (a : ℝ) := by
          have : 52 / Real.log (b : ℝ) = 52 * (1 / Real.log (b : ℝ)) := by ring
          have : 52 / Real.log (a : ℝ) = 52 * (1 / Real.log (a : ℝ)) := by ring
          linarith
  have hRa : |R a / Real.log ((a + 1 : ℕ) : ℝ)| ≤ 52 / Real.log (a : ℝ) := by
    rw [abs_div, abs_of_pos hlogap1_pos]
    calc |R a| / Real.log ((a + 1 : ℕ) : ℝ) ≤ 52 / Real.log ((a + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (hR a (by omega)) hlogap1_pos.le
      _ ≤ 52 / Real.log (a : ℝ) := by
          have : 52 / Real.log ((a + 1 : ℕ) : ℝ) = 52 * (1 / Real.log ((a + 1 : ℕ) : ℝ)) := by ring
          have : 52 / Real.log (a : ℝ) = 52 * (1 / Real.log (a : ℝ)) := by ring
          linarith
  have hmid : |(1 - Real.log (a : ℝ) / Real.log ((a + 1 : ℕ) : ℝ)) -
      (Real.log (Real.log ((a + 1 : ℕ) : ℝ)) - Real.log (Real.log (a : ℝ)))| ≤ 1 / Real.log (a : ℝ) := by
    rw [abs_le]; constructor <;> linarith [hbd_a.1, hbd_a.2, hll_a.1, hll_a.2]
  have htri1 := abs_add_le
    ((R b / Real.log (b : ℝ) - R a / Real.log ((a + 1 : ℕ) : ℝ) +
      ∑ n ∈ Icc (a + 1) (b - 1), R n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) +
    ((1 - Real.log (a : ℝ) / Real.log ((a + 1 : ℕ) : ℝ)) -
      (Real.log (Real.log ((a + 1 : ℕ) : ℝ)) - Real.log (Real.log (a : ℝ)))))
    (∑ n ∈ Icc (a + 1) (b - 1),
      (Real.log (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) -
        (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)))))
  have htri2 := abs_add_le
    (R b / Real.log (b : ℝ) - R a / Real.log ((a + 1 : ℕ) : ℝ) +
      ∑ n ∈ Icc (a + 1) (b - 1), R n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)))
    ((1 - Real.log (a : ℝ) / Real.log ((a + 1 : ℕ) : ℝ)) -
      (Real.log (Real.log ((a + 1 : ℕ) : ℝ)) - Real.log (Real.log (a : ℝ))))
  have htri3 := abs_add_le
    (R b / Real.log (b : ℝ) - R a / Real.log ((a + 1 : ℕ) : ℝ))
    (∑ n ∈ Icc (a + 1) (b - 1), R n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)))
  have htri4 := abs_sub (R b / Real.log (b : ℝ)) (R a / Real.log ((a + 1 : ℕ) : ℝ))
  have h160 : 52 / Real.log (a : ℝ) + 52 / Real.log (a : ℝ) + 52 / Real.log (a : ℝ) +
      1 / Real.log (a : ℝ) + 1 / Real.log (a : ℝ) ≤ 160 / Real.log (a : ℝ) := by
    have : 0 ≤ (Real.log (a : ℝ))⁻¹ := by positivity
    ring_nf; linarith
  linarith

lemma sum_inv_sq_Ioc_le (a : ℕ) (ha : 1 ≤ a) :
    ∀ b, a ≤ b → ∑ n ∈ Ioc a b, (1:ℝ) / (n:ℝ)^2 ≤ 1/(a:ℝ) - 1/(b:ℝ) := by
  intro b hab
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ioc_succ_top (by omega)]
    have hb : (1:ℝ) ≤ b := by exact_mod_cast (le_trans ha hab)
    have key : (1:ℝ) / ((b+1:ℕ):ℝ)^2 ≤ 1/(b:ℝ) - 1/((b+1:ℕ):ℝ) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

lemma exp_le_one_sub {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1/2) :
    Real.exp (-t - 2*t^2) ≤ 1 - t := by
  have hpos : 0 < 1 + t + 2*t^2 := by positivity
  have e1 : 1 + t + 2*t^2 ≤ Real.exp (t + 2*t^2) := by
    have := Real.add_one_le_exp (t + 2*t^2); linarith
  have : Real.exp (-t - 2*t^2) = (Real.exp (t + 2*t^2))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  rw [this]
  calc (Real.exp (t + 2*t^2))⁻¹ ≤ (1 + t + 2*t^2)⁻¹ := inv_anti₀ hpos e1
    _ ≤ 1 - t := by
      rw [inv_le_iff_one_le_mul₀ hpos]
      nlinarith [sq_nonneg t]

lemma mertens_prod_Ioc {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (Real.log a / Real.log b) * Real.exp (-(160 / Real.log a) - 2 / (a:ℝ)) ≤
        ∏ p ∈ (Ioc a b).filter Nat.Prime, (1 - 1/(p:ℝ)) ∧
      ∏ p ∈ (Ioc a b).filter Nat.Prime, (1 - 1/(p:ℝ)) ≤
        (Real.log a / Real.log b) * Real.exp (160 / Real.log a) := by
  set S := (Ioc a b).filter Nat.Prime
  have hM := mertens_second_Ioc_nat ha hab
  have hla : 0 < Real.log (a:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
  have hlb : 0 < Real.log (b:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hp2 : ∀ p ∈ S, (2:ℝ) ≤ p := by
    intro p hp
    have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    exact_mod_cast (by omega : 2 ≤ p)
  have hexpL : Real.exp (-Real.log (Real.log b / Real.log a)) = Real.log a / Real.log b := by
    rw [Real.exp_neg, Real.exp_log (div_pos hlb hla), inv_div]
  set L := Real.log (Real.log b / Real.log a)
  set s1 := ∑ p ∈ S, (1:ℝ) / (p:ℝ)
  have hs1 := abs_le.mp hM
  constructor
  · have hsq : ∑ p ∈ S, 2 * (1/(p:ℝ))^2 ≤ 2 / (a:ℝ) := by
      have hsub : ∑ p ∈ S, (1:ℝ)/(p:ℝ)^2 ≤ ∑ n ∈ Ioc a b, (1:ℝ)/(n:ℝ)^2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => by positivity)
      have ht := sum_inv_sq_Ioc_le a (by omega) b hab
      have : (0:ℝ) ≤ 1/(b:ℝ) := by positivity
      rw [← Finset.mul_sum]
      have e : ∑ p ∈ S, (1/(p:ℝ))^2 = ∑ p ∈ S, (1:ℝ)/(p:ℝ)^2 := by
        refine Finset.sum_congr rfl (fun p _ => by ring)
      rw [e]
      have : (2:ℝ) / (a:ℝ) = 2 * (1/(a:ℝ)) := by ring
      rw [this]; linarith
    have hprod : Real.exp (∑ p ∈ S, (-(1/(p:ℝ)) - 2*(1/(p:ℝ))^2)) ≤
        ∏ p ∈ S, (1 - 1/(p:ℝ)) := by
      rw [Real.exp_sum]
      apply Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
      intro p hp
      have h2 := hp2 p hp
      exact exp_le_one_sub (by positivity) (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
    refine le_trans ?_ hprod
    rw [← hexpL, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    linarith
  · have hprod : ∏ p ∈ S, (1 - 1/(p:ℝ)) ≤ Real.exp (∑ p ∈ S, (-(1/(p:ℝ)))) := by
      rw [Real.exp_sum]
      apply Finset.prod_le_prod₀
      · intro p hp
        have h2 := hp2 p hp
        have : 1/(p:ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        linarith
      · intro p _
        have := Real.add_one_le_exp (-(1/(p:ℝ))); linarith
    refine le_trans hprod ?_
    rw [← hexpL, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [Finset.sum_neg_distrib]
    linarith

end KonMertens
end KonMertensSection

section KonAsySection
open Filter Asymptotics Real Finset Topology
open scoped Classical

namespace KonAsy

lemma ratio_one {α : Type*} {l : Filter α} {f g e : α → ℝ} (hg : ∀ᶠ a in l, 0 < g a)
    (he : Tendsto (fun a => e a / g a) l (𝓝 0)) (h : ∀ᶠ a in l, |f a - g a| ≤ e a) :
    Tendsto (fun a => f a / g a) l (𝓝 1) := by
  have h0 : Tendsto (fun a => f a / g a - 1) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ he
    filter_upwards [hg, h] with a ha hb
    rw [Real.norm_eq_abs, show f a / g a - 1 = (f a - g a) / g a by field_simp, abs_div,
      abs_of_pos ha]
    exact div_le_div_of_nonneg_right hb ha.le
  simpa using h0.add_const 1

lemma hX : Tendsto (fun x : ℕ => (x:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
lemma hL : Tendsto (fun x : ℕ => log (x:ℝ)) atTop atTop := tendsto_log_atTop.comp hX
lemma hU : Tendsto (fun x : ℕ => log (log (x:ℝ))) atTop atTop := tendsto_log_atTop.comp hL
lemma hlU : Tendsto (fun x : ℕ => log (log (log (x:ℝ)))) atTop atTop := tendsto_log_atTop.comp hU

lemma log_div_zero {α : Type*} {l : Filter α} {g : α → ℝ} (hg : Tendsto g l atTop) :
    Tendsto (fun a => log (g a) / g a) l (𝓝 0) :=
  (isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp hg

lemma tend_d : Tendsto (fun x : ℕ => log (⌊log (x:ℝ) ^ 20⌋₊ : ℝ) / (20 * log (log (x:ℝ))))
    atTop (𝓝 1) := by
  refine ratio_one (e := fun _ => log 2) ?_ ?_ ?_
  · filter_upwards [hU.eventually_gt_atTop 0] with x hx; positivity
  · exact tendsto_const_nhds.div_atTop (hU.const_mul_atTop (by norm_num))
  · filter_upwards [hL.eventually_ge_atTop 2] with x hx
    set L := log (x:ℝ)
    have hL20 : (2:ℝ) ≤ L ^ 20 := by
      calc (2:ℝ) ≤ L := hx
        _ ≤ L ^ 20 := le_self_pow₀ (by linarith) (by norm_num)
    have hfl := Nat.floor_le (show 0 ≤ L ^ 20 by positivity)
    have hfl2 := Nat.lt_floor_add_one (L ^ 20)
    have hapos : (0:ℝ) < ⌊L ^ 20⌋₊ := by
      have : (1:ℝ) ≤ ⌊L ^ 20⌋₊ := by
        exact_mod_cast Nat.le_floor (by norm_num; linarith)
      linarith
    have hlog20 : log (L ^ 20) = 20 * log L := by rw [Real.log_pow]; norm_num
    rw [abs_le]; constructor
    · have : log (L ^ 20 / 2) ≤ log (⌊L ^ 20⌋₊ : ℝ) :=
        Real.log_le_log (by positivity) (by linarith)
      rw [Real.log_div (by positivity) (by norm_num), hlog20] at this
      linarith
    · have : log (⌊L ^ 20⌋₊ : ℝ) ≤ log (L ^ 20) := Real.log_le_log hapos hfl
      rw [hlog20] at this
      have : 0 ≤ log (2:ℝ) := Real.log_nonneg (by norm_num)
      linarith

lemma log_z (x : ℕ) (hx : 1 < x) :
    log ((x:ℝ) ^ (log (log (log (x:ℝ))) / (4 * log (log (x:ℝ))))) =
      log (log (log (x:ℝ))) / (4 * log (log (x:ℝ))) * log (x:ℝ) :=
  Real.log_rpow (by exact_mod_cast (by omega : 0 < x)) _

lemma U_le_L : ∀ᶠ x : ℕ in atTop, log (log (x:ℝ)) ≤ log (x:ℝ) := by
  filter_upwards [hL.eventually_gt_atTop 0] with x hx
  have := Real.log_le_sub_one_of_pos hx; linarith

lemma tend_logz : Tendsto (fun x : ℕ =>
    log ((x:ℝ) ^ (log (log (log (x:ℝ))) / (4 * log (log (x:ℝ)))))) atTop atTop := by
  have h4 : Tendsto (fun x : ℕ => log (log (log (x:ℝ))) / 4) atTop atTop :=
    hlU.atTop_div_const (by norm_num)
  refine tendsto_atTop_mono' atTop ?_ h4
  filter_upwards [U_le_L, hU.eventually_gt_atTop 0, hlU.eventually_gt_atTop 0,
    eventually_gt_atTop 1] with x h1 h2 h3 h4
  rw [log_z x h4]
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith

lemma tend_e : Tendsto (fun x : ℕ =>
    log (⌊(x:ℝ) ^ (log (log (log (x:ℝ))) / (4 * log (log (x:ℝ))))⌋₊ : ℝ) /
      log ((x:ℝ) ^ (log (log (log (x:ℝ))) / (4 * log (log (x:ℝ)))))) atTop (𝓝 1) := by
  refine ratio_one (e := fun _ => log 2) ?_ ?_ ?_
  · exact tend_logz.eventually_gt_atTop 0
  · exact tendsto_const_nhds.div_atTop tend_logz
  · filter_upwards [tend_logz.eventually_ge_atTop (log 2), eventually_gt_atTop 1] with x hx hx1
    set z := (x:ℝ) ^ (log (log (log (x:ℝ))) / (4 * log (log (x:ℝ))))
    have zpos : 0 < z := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < x)) _
    have hz2 : (2:ℝ) ≤ z := by
      have := Real.exp_le_exp.mpr hx
      rwa [Real.exp_log (by norm_num), Real.exp_log zpos] at this
    have hfl := Nat.floor_le zpos.le
    have hfl2 := Nat.lt_floor_add_one z
    have hapos : (0:ℝ) < ⌊z⌋₊ := by
      have : (1:ℝ) ≤ ⌊z⌋₊ := by exact_mod_cast Nat.le_floor (by norm_num; linarith)
      linarith
    rw [abs_le]; constructor
    · have : log (z / 2) ≤ log (⌊z⌋₊ : ℝ) := Real.log_le_log (by positivity) (by linarith)
      rw [Real.log_div zpos.ne' (by norm_num)] at this
      linarith
    · have : log (⌊z⌋₊ : ℝ) ≤ log z := Real.log_le_log hapos hfl
      have : 0 ≤ log (2:ℝ) := Real.log_nonneg (by norm_num)
      linarith

lemma tend_b (c : ℝ) (hc : 0 < c) : Tendsto (fun x : ℕ =>
    log (c * (x:ℝ) * log (x:ℝ) * log (log (log (x:ℝ))) / log (log (x:ℝ))) / log (x:ℝ))
    atTop (𝓝 1) := by
  refine ratio_one (e := fun x : ℕ => 2 * log (log (x:ℝ))) ?_ ?_ ?_
  · exact hL.eventually_gt_atTop 0
  · simpa [mul_div_assoc] using (log_div_zero hL).const_mul 2
  · filter_upwards [U_le_L, hU.eventually_gt_atTop 0, hlU.eventually_ge_atTop (1/c),
      hL.eventually_ge_atTop c, eventually_gt_atTop 1] with x h1 h2 h3 h4 h5
    set L := log (x:ℝ)
    set U := log L
    set lU := log U
    have Xpos : (0:ℝ) < x := by exact_mod_cast (by omega : 0 < x)
    have Lpos : 0 < L := by linarith
    have lUpos : 0 < lU := lt_of_lt_of_le (by positivity) h3
    have q_pos : 0 < c * L * lU / U := by positivity
    have e1 : c * (x:ℝ) * L * lU / U = (x:ℝ) * (c * L * lU / U) := by ring
    rw [e1, Real.log_mul Xpos.ne' q_pos.ne']
    have lo : 1 ≤ c * L * lU / U := by
      rw [le_div_iff₀ h2]
      have : 1 ≤ c * lU := by rw [div_le_iff₀ hc] at h3; linarith
      nlinarith
    have hi : c * L * lU / U ≤ L ^ 2 := by
      rw [div_le_iff₀ h2]
      have : lU ≤ U := by have := Real.log_le_sub_one_of_pos h2; linarith
      have k := mul_le_mul h4 this lUpos.le Lpos.le
      nlinarith [mul_le_mul_of_nonneg_left k Lpos.le]
    have l0 : 0 ≤ log (c * L * lU / U) := Real.log_nonneg lo
    have l1 : log (c * L * lU / U) ≤ 2 * U := by
      have := Real.log_le_log q_pos hi
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    rw [show log (x:ℝ) + log (c * L * lU / U) - L = log (c * L * lU / U) by ring, abs_le]
    constructor <;> linarith

lemma card_primes_Ioc (x n : ℕ) (h : x ≤ n) :
    (((Ioc x n).filter Nat.Prime).card : ℝ) = (Nat.primeCounting n : ℝ) - Nat.primeCounting x := by
  have hsplit : (Nat.primesLE n) = (Nat.primesLE x) ∪ ((Ioc x n).filter Nat.Prime) := by
    ext p; simp [Nat.mem_primesLE, Finset.mem_Ioc]; constructor
    · rintro ⟨h1, h2⟩; by_cases hp : p ≤ x
      · exact Or.inl ⟨hp, h2⟩
      · exact Or.inr ⟨⟨by omega, h1⟩, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩)
      · exact ⟨by omega, h2⟩
      · exact ⟨h2, h3⟩
  have hdisj : Disjoint (Nat.primesLE x) ((Ioc x n).filter Nat.Prime) := by
    rw [Finset.disjoint_left]; intro p hp hq
    have := Nat.le_of_mem_primesLE hp
    have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
    omega
  have := Finset.card_union_of_disjoint hdisj
  rw [← hsplit, Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at this
  rw [this]; push_cast; ring

lemma pi_equiv (hθ : Chebyshev.theta ~[atTop] id) :
    (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ)) ~[atTop] fun x => x / Real.log x := by
  have h1 : (fun x => Chebyshev.theta x / Real.log x) ~[atTop] (fun x => x / Real.log x) :=
    hθ.div IsEquivalent.refl
  have hsmall : (fun x : ℝ => x / Real.log x ^ 2) =o[atTop] (fun x => x / Real.log x) := by
    have e : (fun x : ℝ => x / Real.log x ^ 2) = fun x => (x / Real.log x) * (Real.log x)⁻¹ := by
      funext x; field_simp
    rw [e]
    have hinv : (fun x : ℝ => (Real.log x)⁻¹) =o[atTop] (fun _ => (1:ℝ)) :=
      (isLittleO_one_iff ℝ).mpr tendsto_log_atTop.inv_tendsto_atTop
    simpa using (isBigO_refl (fun x : ℝ => x / Real.log x) atTop).mul_isLittleO hinv
  have h2 := Chebyshev.primeCounting_sub_theta_div_log_isBigO.trans_isLittleO hsmall
  have := h1.add_isLittleO h2
  refine this.congr_left ?_
  filter_upwards with x
  simp only [Pi.add_apply]
  ring

noncomputable def yv (c : ℝ) (x : ℕ) : ℝ :=
  c * (x:ℝ) * log (x:ℝ) * log (log (log (x:ℝ))) / log (log (x:ℝ))

lemma y_ge (c : ℝ) (hc : 0 < c) : ∀ᶠ x : ℕ in atTop,
    (x:ℝ) * (c * log (log (log (x:ℝ)))) ≤ yv c x := by
  filter_upwards [U_le_L, hU.eventually_gt_atTop 0, hlU.eventually_gt_atTop 0,
    eventually_gt_atTop 1] with x h1 h2 h3 h4
  have Xpos : (0:ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  unfold yv
  rw [le_div_iff₀ h2]
  have : 0 ≤ (x:ℝ) * c * log (log (log (x:ℝ))) := by positivity
  nlinarith

lemma y_ge_X (c : ℝ) (hc : 0 < c) : ∀ᶠ x : ℕ in atTop, (x:ℝ) ≤ yv c x := by
  filter_upwards [y_ge c hc, hlU.eventually_ge_atTop (1/c)] with x h1 h2
  have : 1 ≤ c * log (log (log (x:ℝ))) := by rw [div_le_iff₀ hc] at h2; linarith
  nlinarith [show (0:ℝ) ≤ x by positivity]

lemma tend_y (c : ℝ) (hc : 0 < c) : Tendsto (yv c) atTop atTop :=
  tendsto_atTop_mono' atTop (y_ge_X c hc) hX

lemma pi_ratio (hθ : Chebyshev.theta ~[atTop] id) :
    Tendsto (fun t : ℝ => (Nat.primeCounting ⌊t⌋₊ : ℝ) / (t / log t)) atTop (𝓝 1) := by
  have h := (isEquivalent_iff_tendsto_one (v := fun t : ℝ => t / log t) ?_).mp (pi_equiv hθ)
  · exact h
  · filter_upwards [eventually_gt_atTop 1] with t ht
    have : 0 < log t := Real.log_pos ht
    positivity

lemma tend_A1 (hθ : Chebyshev.theta ~[atTop] id) (c : ℝ) (hc : 0 < c) :
    Tendsto (fun x : ℕ => (Nat.primeCounting ⌊yv c x⌋₊ : ℝ) / (yv c x / log (yv c x)))
      atTop (𝓝 1) :=
  (pi_ratio hθ).comp (tend_y c hc)

lemma tend_A2 (hθ : Chebyshev.theta ~[atTop] id) (c : ℝ) (hc : 0 < c) :
    Tendsto (fun x : ℕ => (Nat.primeCounting x : ℝ) / (yv c x / log (yv c x)))
      atTop (𝓝 0) := by
  have hpi : ∀ᶠ x : ℕ in atTop, (Nat.primeCounting x : ℝ) ≤ 2 * ((x:ℝ) / log (x:ℝ)) := by
    have := ((pi_ratio hθ).comp hX).eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))
    filter_upwards [this, eventually_gt_atTop 1] with x hx hx1
    simp only [Function.comp, Nat.floor_natCast] at hx
    have : 0 < (x:ℝ) / log (x:ℝ) := by
      have : 0 < log (x:ℝ) := Real.log_pos (by exact_mod_cast hx1)
      have : (0:ℝ) < x := by positivity
      positivity
    rw [div_lt_iff₀ this] at hx; linarith
  have hb := (tend_b c hc).eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))
  have hlim : Tendsto (fun x : ℕ => 4 / (c * log (log (log (x:ℝ))))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hlU.const_mul_atTop hc)
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [tend_y c hc |>.eventually_gt_atTop 1] with x hx
    have : 0 < log (yv c x) := Real.log_pos hx
    have : 0 < yv c x := by linarith
    positivity
  · filter_upwards [hpi, hb, y_ge c hc, hlU.eventually_gt_atTop 0, hL.eventually_gt_atTop 0,
      tend_y c hc |>.eventually_gt_atTop 1, eventually_gt_atTop 1] with x h1 h2 h3 h4 h5 h6 h7
    have Xpos : (0:ℝ) < x := by exact_mod_cast (by omega : 0 < x)
    set Y := yv c x
    set L := log (x:ℝ)
    set w := c * log (log (log (x:ℝ)))
    have wpos : 0 < w := by positivity
    have lY : 0 < log Y := Real.log_pos h6
    have Ypos : 0 < Y := by linarith
    change log Y / L < 2 at h2
    rw [div_lt_iff₀ h5] at h2
    rw [div_div_eq_mul_div, div_le_div_iff₀ Ypos wpos]
    have k1 : (Nat.primeCounting x : ℝ) * log Y ≤ 2 * ((x:ℝ) / L) * (2 * L) :=
      mul_le_mul h1 h2.le lY.le (by positivity)
    have k2 : 2 * ((x:ℝ) / L) * (2 * L) = 4 * x := by field_simp; ring
    have k3 : (x:ℝ) * w ≤ Y := h3
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.primeCounting x)]

lemma tend_V (hθ : Chebyshev.theta ~[atTop] id) (c : ℝ) (hc : 0 < c) :
    Tendsto (fun x : ℕ => ((((Ioc x ⌊yv c x⌋₊).filter Nat.Prime).card : ℕ) : ℝ) /
      (yv c x / log (yv c x))) atTop (𝓝 1) := by
  have := (tend_A1 hθ c hc).sub (tend_A2 hθ c hc)
  rw [sub_zero] at this
  refine this.congr' ?_
  filter_upwards [y_ge_X c hc] with x hx
  have hxy : x ≤ ⌊yv c x⌋₊ := Nat.le_floor hx
  rw [card_primes_Ioc x _ hxy, sub_div]

noncomputable def zv (x : ℕ) : ℝ := (x:ℝ) ^ (log (log (log (x:ℝ))) / (4 * log (log (x:ℝ))))
noncomputable def av (x : ℕ) : ℕ := ⌊log (x:ℝ) ^ 20⌋₊

lemma tend_loga : Tendsto (fun x : ℕ => log (av x : ℝ)) atTop atTop := by
  have h := tend_d.pos_mul_atTop (by norm_num : (0:ℝ) < 1)
    (hU.const_mul_atTop (by norm_num : (0:ℝ) < 20))
  refine h.congr' ?_
  filter_upwards [hU.eventually_gt_atTop 0] with x hx
  unfold av
  field_simp

lemma a_ge_two : ∀ᶠ x : ℕ in atTop, 2 ≤ av x := by
  filter_upwards [hL.eventually_ge_atTop 2] with x hx
  unfold av
  apply Nat.le_floor
  have : log (x:ℝ) ≤ log (x:ℝ) ^ 20 := le_self_pow₀ (by linarith) (by norm_num)
  push_cast; linarith

lemma L20_le_z : ∀ᶠ x : ℕ in atTop, log (x:ℝ) ^ 20 ≤ zv x := by
  have hb := hL.eventually ((isLittleO_pow_log_id_atTop (n := 2)).bound
    (show (0:ℝ) < 1/80 by norm_num))
  filter_upwards [hb, hU.eventually_gt_atTop 0, hlU.eventually_ge_atTop 1,
    hL.eventually_gt_atTop 0, eventually_gt_atTop 1] with x h1 h2 h3 h4 h5
  set L := log (x:ℝ)
  set U := log L
  set lU := log U
  simp only [Real.norm_eq_abs, id] at h1
  rw [abs_of_nonneg (by positivity), abs_of_pos h4] at h1
  have key : 20 * U ≤ lU / (4 * U) * L := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  have zpos : 0 < zv x := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < x)) _
  have hz : log (zv x) = lU / (4 * U) * L := log_z x h5
  have e1 : log (L ^ 20) = 20 * U := by rw [Real.log_pow]; norm_num; rfl
  have : log (L ^ 20) ≤ log (zv x) := by rw [e1, hz]; exact key
  exact (Real.log_le_log_iff (by positivity) zpos).mp this

lemma a_le_b : ∀ᶠ x : ℕ in atTop, av x ≤ ⌊zv x⌋₊ := by
  filter_upwards [L20_le_z] with x h
  exact Nat.floor_le_floor h

lemma two_b_le_x : ∀ᶠ x : ℕ in atTop, 2 * ⌊zv x⌋₊ ≤ x := by
  filter_upwards [hU.eventually_gt_atTop 0, eventually_ge_atTop 4] with x h2 h4
  have X4 : (4:ℝ) ≤ x := by exact_mod_cast h4
  have Xpos : (0:ℝ) < x := by linarith
  have lUle : log (log (log (x:ℝ))) / (4 * log (log (x:ℝ))) ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    have := Real.log_le_sub_one_of_pos h2; linarith
  have hz : zv x ≤ (x:ℝ) ^ (1/2:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) lUle
  have hs : (x:ℝ) ^ (1/2:ℝ) = √(x:ℝ) := (Real.sqrt_eq_rpow _).symm
  have hsq : √(x:ℝ) * √(x:ℝ) = x := Real.mul_self_sqrt Xpos.le
  have hs2 : 2 ≤ √(x:ℝ) := by
    rw [show (2:ℝ) = √4 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt X4
  have zpos : 0 ≤ zv x := (Real.rpow_pos_of_pos Xpos _).le
  have hfl := Nat.floor_le zpos
  have : (2 * ⌊zv x⌋₊ : ℝ) ≤ x := by nlinarith
  exact_mod_cast this

lemma S_eq : ∀ᶠ x : ℕ in atTop,
    (range (⌊zv x⌋₊+1)).filter (fun p : ℕ => p.Prime ∧ p ∉ (Ioc (x/2) x).filter Nat.Prime ∧
      log (x:ℝ)^20 < p) = (Ioc (av x) ⌊zv x⌋₊).filter Nat.Prime := by
  filter_upwards [two_b_le_x] with x hx
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc, av]
  rw [Nat.floor_lt (by positivity)]
  constructor
  · rintro ⟨h1, h2, _, h4⟩; exact ⟨⟨h4, by omega⟩, h2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by omega, h3, fun h => by omega, h1⟩

lemma tend_c (hMP : ∀ a b : ℕ, 2 ≤ a → a ≤ b →
      (Real.log a / Real.log b) * Real.exp (-(160 / Real.log a) - 2 / (a:ℝ)) ≤
        ∏ p ∈ (Ioc a b).filter Nat.Prime, (1 - 1/(p:ℝ)) ∧
      ∏ p ∈ (Ioc a b).filter Nat.Prime, (1 - 1/(p:ℝ)) ≤
        (Real.log a / Real.log b) * Real.exp (160 / Real.log a)) :
    Tendsto (fun x : ℕ => (∏ p ∈ (Ioc (av x) ⌊zv x⌋₊).filter Nat.Prime, (1 - 1/(p:ℝ))) /
      (log (av x : ℝ) / log (⌊zv x⌋₊ : ℝ))) atTop (𝓝 1) := by
  have t0 : Tendsto (fun x : ℕ => 1 / log (av x : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tend_loga
  have lo : Tendsto (fun x : ℕ => Real.exp (-(162 * (1 / log (av x : ℝ))))) atTop (𝓝 1) := by
    have := ((t0.const_mul 162).neg).rexp; simpa using this
  have hi : Tendsto (fun x : ℕ => Real.exp (160 * (1 / log (av x : ℝ)))) atTop (𝓝 1) := by
    have := (t0.const_mul 160).rexp; simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  all_goals
    filter_upwards [a_ge_two, a_le_b, tend_loga.eventually_gt_atTop 0] with x h2 hab hla
    have hlb : 0 < log (⌊zv x⌋₊ : ℝ) := by
      apply Real.log_pos; exact_mod_cast (by omega : 1 < ⌊zv x⌋₊)
    have q : 0 < log (av x : ℝ) / log (⌊zv x⌋₊ : ℝ) := div_pos hla hlb
    obtain ⟨m1, m2⟩ := hMP (av x) ⌊zv x⌋₊ h2 hab
  · rw [le_div_iff₀ q]
    have h2a : 2 / (av x : ℝ) ≤ 2 / log (av x : ℝ) := by
      apply div_le_div_of_nonneg_left (by norm_num) hla
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < av x by positivity); linarith
    have hexp : Real.exp (-(162 * (1 / log (av x : ℝ)))) ≤
        Real.exp (-(160 / log (av x : ℝ)) - 2 / (av x : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have e : 162 * (1 / log (av x : ℝ)) = 160 / log (av x : ℝ) + 2 / log (av x : ℝ) := by ring
      linarith
    calc Real.exp (-(162 * (1 / log (av x : ℝ)))) * (log (av x : ℝ) / log (⌊zv x⌋₊ : ℝ))
        = (log (av x : ℝ) / log (⌊zv x⌋₊ : ℝ)) * Real.exp (-(162 * (1 / log (av x : ℝ)))) := by ring
      _ ≤ (log (av x : ℝ) / log (⌊zv x⌋₊ : ℝ)) *
          Real.exp (-(160 / log (av x : ℝ)) - 2 / (av x : ℝ)) := mul_le_mul_of_nonneg_left hexp q.le
      _ ≤ _ := m1
  · rw [div_le_iff₀ q]
    calc _ ≤ _ := m2
      _ = Real.exp (160 * (1 / log (av x : ℝ))) * (log (av x : ℝ) / log (⌊zv x⌋₊ : ℝ)) := by
        rw [mul_one_div, mul_comm]

def H1 : Prop := ∀ c : ℝ, 0<c → ∀ᶠ x : ℕ in atTop,
  let X : ℝ := x
  let U := log (log X)
  let y := c*X*log X*log U/U
  let z := X^(log U/(4*U))
  let P := (Ioc (x/2) x).filter Nat.Prime
  let S := (range (⌊z⌋₊+1)).filter (fun p : ℕ => p.Prime ∧ p ∉ P ∧ log X^20 < p)
  let V := (Ioc x ⌊y⌋₊).filter Nat.Prime
  let M := (V.card:ℝ)*(∏ p ∈ S,(1-1/(p:ℝ)))
  0 < ⌊y⌋₊ ∧ 1 < log X^20 ∧ exp ((log ⌊y⌋₊ / log 2)/(log X^20-1)) ≤ 1+1/128 ∧
  128 ≤ M ∧ 60*c*(X*U/log X) ≤ M ∧ M ≤ 100*c*(X*U/log X)

theorem first_moment (hθ : Chebyshev.theta ~[atTop] id)
    (hMP : ∀ a b : ℕ, 2 ≤ a → a ≤ b →
      (Real.log a / Real.log b) * Real.exp (-(160 / Real.log a) - 2 / (a:ℝ)) ≤
        ∏ p ∈ (Ioc a b).filter Nat.Prime, (1 - 1/(p:ℝ)) ∧
      ∏ p ∈ (Ioc a b).filter Nat.Prime, (1 - 1/(p:ℝ)) ≤
        (Real.log a / Real.log b) * Real.exp (160 / Real.log a)) : H1 := by
  intro c hc
  have tF : Tendsto (fun x : ℕ =>
      ((((Ioc x ⌊yv c x⌋₊).filter Nat.Prime).card : ℕ) : ℝ) / (yv c x / log (yv c x)) *
      ((∏ p ∈ (Ioc (av x) ⌊zv x⌋₊).filter Nat.Prime, (1 - 1/(p:ℝ))) /
        (log (av x : ℝ) / log (⌊zv x⌋₊ : ℝ))) *
      (log (av x : ℝ) / (20 * log (log (x:ℝ)))) *
      (log (⌊zv x⌋₊ : ℝ) / log (zv x))⁻¹ *
      (log (yv c x) / log (x:ℝ))⁻¹ * 80) atTop (𝓝 (1*1*1*1⁻¹*1⁻¹*80)) := by
    exact ((((((tend_V hθ c hc).mul (tend_c hMP)).mul tend_d).mul
      (tend_e.inv₀ one_ne_zero)).mul ((tend_b c hc).inv₀ one_ne_zero)).mul tendsto_const_nhds)
  rw [show (1:ℝ)*1*1*1⁻¹*1⁻¹*80 = 80 by norm_num] at tF
  have ev := tF.eventually (Ioo_mem_nhds (show (60:ℝ) < 80 by norm_num) (show (80:ℝ) < 100 by norm_num))
  have hbx := (tend_b c hc).eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))
  have hsmall := hX.eventually (show ∀ᶠ t : ℝ in atTop, ‖log t‖ ≤ (60*c/128) * ‖id t‖ from
    isLittleO_log_id_atTop.bound (by positivity))
  filter_upwards [ev, hbx, hsmall, S_eq, y_ge_X c hc, tend_loga.eventually_gt_atTop 0,
    a_ge_two, a_le_b, hU.eventually_ge_atTop 1, hlU.eventually_gt_atTop 0,
    hL.eventually_ge_atTop 2, tend_y c hc |>.eventually_gt_atTop 2, eventually_gt_atTop 1]
    with x hF hb hs hS hyX hla h2a hab hU1 hlU hL2 hy2 hx1
  have hS' : (range (⌊(x:ℝ) ^ (log (log (log (x:ℝ))) / (4 * log (log (x:ℝ))))⌋₊+1)).filter
      (fun p : ℕ => p.Prime ∧ p ∉ (Ioc (x/2) x).filter Nat.Prime ∧ log (x:ℝ)^20 < p) =
      (Ioc (av x) ⌊zv x⌋₊).filter Nat.Prime := hS
  intro X U y z P S V M
  have hSS : S = (Ioc (av x) ⌊zv x⌋₊).filter Nat.Prime := hS'
  have hyy : y = yv c x := rfl
  set L := log (x:ℝ) with hLdef
  set lU := log U with hlUdef
  have Xpos : (0:ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have Lpos : 0 < L := by linarith
  have Upos : 0 < U := by linarith
  have ypos : 0 < y := by rw [hyy]; linarith
  have lypos : 0 < log y := Real.log_pos (by rw [hyy]; linarith)
  have hlb : 0 < log (⌊zv x⌋₊ : ℝ) := by
    apply Real.log_pos; exact_mod_cast (by omega : 1 < ⌊zv x⌋₊)
  have hlz : log (zv x) = lU / (4 * U) * L := log_z x hx1
  have lzpos : 0 < log (zv x) := by rw [hlz]; positivity
  have Dpos : 0 < c * (X * U / L) := by positivity
  have key : M / (c * (X * U / L)) =
      ((V.card : ℕ) : ℝ) / (y / log y) *
      ((∏ p ∈ (Ioc (av x) ⌊zv x⌋₊).filter Nat.Prime, (1 - 1/(p:ℝ))) /
        (log (av x : ℝ) / log (⌊zv x⌋₊ : ℝ))) *
      (log (av x : ℝ) / (20 * U)) *
      (log (⌊zv x⌋₊ : ℝ) / log (zv x))⁻¹ *
      (log y / L)⁻¹ * 80 := by
    have hM : M = ((V.card : ℕ) : ℝ) *
        ∏ p ∈ (Ioc (av x) ⌊zv x⌋₊).filter Nat.Prime, (1 - 1/(p:ℝ)) := by
      simp only [M, hSS]
    rw [hM, hlz]
    have hy' : y = c * X * L * lU / U := rfl
    rw [hy']
    rw [hy'] at lypos ypos
    field_simp
    ring
  have hF' : 60 < M / (c * (X * U / L)) ∧ M / (c * (X * U / L)) < 100 := by
    rw [key]; exact hF
  obtain ⟨f1, f2⟩ := hF'
  rw [lt_div_iff₀ Dpos] at f1
  rw [div_lt_iff₀ Dpos] at f2
  have g5 : 60*c*(X*U/L) ≤ M := by linarith
  have g6 : M ≤ 100*c*(X*U/L) := by linarith
  refine ⟨?_, ?_, ?_, ?_, g5, g6⟩
  · exact Nat.floor_pos.mpr (by rw [hyy]; linarith)
  · have : L ≤ L ^ 20 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  · have hfy : (1:ℝ) ≤ ⌊y⌋₊ := by exact_mod_cast Nat.le_floor (by rw [hyy]; norm_num; linarith)
    have l0 : 0 ≤ log (⌊y⌋₊ : ℝ) := Real.log_nonneg hfy
    have l1 : log (⌊y⌋₊ : ℝ) ≤ 2 * L := by
      have := Real.log_le_log (by linarith) (Nat.floor_le ypos.le)
      have hb' : log y < 2 * L := by
        have := hb; change log y / L < 2 at this
        rwa [div_lt_iff₀ Lpos] at this
      linarith
    have l2 : (2:ℝ) ^ 19 * L ≤ L ^ 20 := by
      have h19 : (2:ℝ) ^ 19 ≤ L ^ 19 := pow_le_pow_left₀ (by norm_num) hL2 19
      calc (2:ℝ) ^ 19 * L ≤ L ^ 19 * L := mul_le_mul_of_nonneg_right h19 (by linarith)
        _ = L ^ 20 := by ring
    have l2' : (524288:ℝ) * L ≤ L ^ 20 := by norm_num at l2; linarith
    have l3 : 0 < L ^ 20 - 1 := by linarith
    have hlog2 := Real.log_two_gt_d9
    have l4 : (0.69:ℝ) * (L ^ 20 - 1) ≤ log 2 * (L ^ 20 - 1) :=
      mul_le_mul_of_nonneg_right (by linarith) l3.le
    have t1 : (log (⌊y⌋₊ : ℝ) / log 2) / (L ^ 20 - 1) ≤ 1 / 129 := by
      rw [div_div, div_le_div_iff₀ (mul_pos (by linarith) l3) (by norm_num)]
      linarith
    have t0 : 0 ≤ (log (⌊y⌋₊ : ℝ) / log 2) / (L ^ 20 - 1) :=
      div_nonneg (div_nonneg l0 (by linarith)) l3.le
    calc Real.exp ((log (⌊y⌋₊ : ℝ) / log 2) / (L ^ 20 - 1)) ≤ Real.exp (1/129) :=
          Real.exp_le_exp.mpr t1
      _ ≤ 1 / (1 - 1/129) := (Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)).le
      _ = 1 + 1/128 := by norm_num
  · simp only [Real.norm_eq_abs, id] at hs
    rw [abs_of_pos Lpos, abs_of_pos Xpos] at hs
    have : 128 ≤ 60*c*(X*U/L) := by
      rw [show 60*c*(X*U/L) = (60*c*X*U)/L by ring, le_div_iff₀ Lpos]
      have k : 60*c*X ≤ 60*c*X*U := le_mul_of_one_le_right (by positivity) hU1
      have k2 : 128 * L ≤ 60*c*X := by
        have : 128 * (60 * c / 128 * (x:ℝ)) = 60*c*X := by ring
        linarith
      linarith
    linarith

end KonAsy
end KonAsySection

theorem OMA.solution : OMA.R_Erdos687_erdos_687_variants_fgkmt_R1_H1_R1.H1 :=
  KonAsy.first_moment Chebyshev.isEquivalent_theta_id (fun _ _ h1 h2 => KonMertens.mertens_prod_Ioc h1 h2)

end FgkmtInput11
