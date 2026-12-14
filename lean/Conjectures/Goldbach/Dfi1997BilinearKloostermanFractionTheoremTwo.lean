import Mathlib
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions

namespace Conjectures.Goldbach.Dfi1997TheoremTwoAux

private lemma norm_exp_phase (a m n : ℕ) :
    ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      (((a * (m : ZMod n)⁻¹.val : ℕ) : ℝ) : ℂ) / (n : ℂ))‖ = 1 := by
  have harg :
      2 * (Real.pi : ℂ) * Complex.I *
        (((a * (m : ZMod n)⁻¹.val : ℕ) : ℝ) : ℂ) / (n : ℂ) =
      (((2 * Real.pi * ((a * (m : ZMod n)⁻¹.val : ℕ) : ℝ) / (n : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma sum_norm_le_sqrt_card_mul_l2 (K : ℕ) (f : ℕ → ℂ) :
    (∑ k ∈ Finset.Ioc K (2 * K), ‖f k‖) ≤
      Real.sqrt (K : ℝ) * Real.sqrt (∑ k ∈ Finset.Ioc K (2 * K), ‖f k‖ ^ 2) := by
  have hcard : (Finset.Ioc K (2 * K)).card = K := by
    rw [Nat.card_Ioc]
    omega
  have hcs :
      (∑ k ∈ Finset.Ioc K (2 * K), (1 : ℝ) * ‖f k‖) ^ 2 ≤
        (∑ k ∈ Finset.Ioc K (2 * K), (1 : ℝ) ^ 2) *
          (∑ k ∈ Finset.Ioc K (2 * K), ‖f k‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ioc K (2 * K)) (fun _ => (1 : ℝ)) (fun k => ‖f k‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hcard] at hcs
  have hnonneg_sum : 0 ≤ ∑ k ∈ Finset.Ioc K (2 * K), ‖f k‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hnonneg_sq : 0 ≤ ∑ k ∈ Finset.Ioc K (2 * K), ‖f k‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsqrt :
      ∑ k ∈ Finset.Ioc K (2 * K), ‖f k‖ ≤
        Real.sqrt ((K : ℝ) * ∑ k ∈ Finset.Ioc K (2 * K), ‖f k‖ ^ 2) := by
    rw [← Real.sqrt_sq hnonneg_sum]
    exact Real.sqrt_le_sqrt hcs
  rwa [Real.sqrt_mul (Nat.cast_nonneg K)] at hsqrt

private lemma trivial_bilinear_bound (a M N : ℕ) (α β : ℕ → ℂ) :
    (letI := Classical.propDecidable;
    ‖∑ m ∈ Finset.Ioc M (2 * M),
        ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n : ℕ => Nat.Coprime m n),
          α m * β n *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
              (((a * (m : ZMod n)⁻¹.val : ℕ) : ℝ) : ℂ) / (n : ℂ))‖) ≤
      Real.sqrt ((M : ℝ) * (N : ℝ)) *
        Real.sqrt (∑ m ∈ Finset.Ioc M (2 * M), ‖α m‖ ^ 2) *
        Real.sqrt (∑ n ∈ Finset.Ioc N (2 * N), ‖β n‖ ^ 2) := by
  let _ := Classical.propDecidable
  have h1 :
      ‖∑ m ∈ Finset.Ioc M (2 * M),
          ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n : ℕ => Nat.Coprime m n),
            α m * β n *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                (((a * (m : ZMod n)⁻¹.val : ℕ) : ℝ) : ℂ) / (n : ℂ))‖ ≤
        ∑ m ∈ Finset.Ioc M (2 * M),
          ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n : ℕ => Nat.Coprime m n),
            ‖α m‖ * ‖β n‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    rw [norm_mul, norm_mul, norm_exp_phase, mul_one]
  have h2 :
      (∑ m ∈ Finset.Ioc M (2 * M),
          ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n : ℕ => Nat.Coprime m n),
            ‖α m‖ * ‖β n‖) ≤
        (∑ m ∈ Finset.Ioc M (2 * M), ‖α m‖) * (∑ n ∈ Finset.Ioc N (2 * N), ‖β n‖) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun m _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun n _ _ => mul_nonneg (norm_nonneg (α m)) (norm_nonneg (β n))
  have hM := sum_norm_le_sqrt_card_mul_l2 M α
  have hN := sum_norm_le_sqrt_card_mul_l2 N β
  have h3 :
      (∑ m ∈ Finset.Ioc M (2 * M), ‖α m‖) * (∑ n ∈ Finset.Ioc N (2 * N), ‖β n‖) ≤
        (Real.sqrt (M : ℝ) * Real.sqrt (∑ m ∈ Finset.Ioc M (2 * M), ‖α m‖ ^ 2)) *
          (Real.sqrt (N : ℝ) * Real.sqrt (∑ n ∈ Finset.Ioc N (2 * N), ‖β n‖ ^ 2)) :=
    mul_le_mul hM hN (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  calc
    ‖∑ m ∈ Finset.Ioc M (2 * M),
        ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n : ℕ => Nat.Coprime m n),
          α m * β n *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
              (((a * (m : ZMod n)⁻¹.val : ℕ) : ℝ) : ℂ) / (n : ℂ))‖
      ≤ (∑ m ∈ Finset.Ioc M (2 * M), ‖α m‖) * (∑ n ∈ Finset.Ioc N (2 * N), ‖β n‖) :=
        h1.trans h2
    _ ≤ (Real.sqrt (M : ℝ) * Real.sqrt (∑ m ∈ Finset.Ioc M (2 * M), ‖α m‖ ^ 2)) *
          (Real.sqrt (N : ℝ) * Real.sqrt (∑ n ∈ Finset.Ioc N (2 * N), ‖β n‖ ^ 2)) := h3
    _ = Real.sqrt ((M : ℝ) * (N : ℝ)) *
          Real.sqrt (∑ m ∈ Finset.Ioc M (2 * M), ‖α m‖ ^ 2) *
          Real.sqrt (∑ n ∈ Finset.Ioc N (2 * N), ‖β n‖ ^ 2) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg M)]
        ring

private lemma floor_two_mul_nat (K : ℕ) :
    ⌊((2 * K : ℕ) : ℝ)⌋₊ = 2 * K ∧ ⌊((2 * K : ℕ) : ℝ) / 2⌋₊ = K := by
  constructor
  · exact Nat.floor_natCast (2 * K)
  · have h : ((2 * K : ℕ) : ℝ) / 2 = (K : ℝ) := by
      push_cast
      ring
    rw [h, Nat.floor_natCast K]

private lemma sum_eq_bettin_chandee (a M N : ℕ) (α β : ℕ → ℂ) :
    (letI := Classical.propDecidable;
      ∑ m ∈ Finset.Ioc M (2 * M),
        ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n : ℕ => Nat.Coprime m n),
          α m * β n *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
              (((a * (m : ZMod n)⁻¹.val : ℕ) : ℝ) : ℂ) / (n : ℂ))) =
      (letI := Classical.propDecidable;
      ∑ m ∈ Finset.Ioc ⌊((2 * M : ℕ) : ℝ) / 2⌋₊ ⌊((2 * M : ℕ) : ℝ)⌋₊,
        ∑ n ∈ (Finset.Ioc ⌊((2 * N : ℕ) : ℝ) / 2⌋₊ ⌊((2 * N : ℕ) : ℝ)⌋₊).filter
            (fun n : ℕ => Nat.Coprime m n),
          (let inv_m : ℤ := (ZMod.val ((m : ZMod n)⁻¹) : ℕ);
           α m * β n *
             Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
               ((((a : ℤ) * inv_m : ℤ) : ℂ) / (n : ℂ))))) := by
  classical
  have hM := floor_two_mul_nat M
  have hN := floor_two_mul_nat N
  rw [hM.1, hM.2, hN.1, hN.2]
  refine Finset.sum_congr rfl fun m _ => ?_
  refine Finset.sum_congr (by ext n; simp only [Finset.mem_filter]) fun n _ => ?_
  dsimp only
  congr 2
  rw [mul_div_assoc]
  congr 1

end Conjectures.Goldbach.Dfi1997TheoremTwoAux

theorem Conjectures.Goldbach.Dfi1997BilinearKloostermanFractionTheoremTwo : (letI := Classical.propDecidable;
∀ (ε : ℝ), 0 < ε →
  ∃ (C : ℝ), 0 < C ∧
    ∀ (a M N : ℕ) (α β : ℕ → ℂ),
      1 ≤ a → 1 ≤ M → 1 ≤ N →
      ‖∑ m ∈ Finset.Ioc M (2 * M),
          ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n : ℕ => Nat.Coprime m n),
            α m * β n *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                (((a * (m : ZMod n)⁻¹.val : ℕ) : ℝ) : ℂ) / (n : ℂ))‖ ≤
        C * Real.sqrt (∑ m ∈ Finset.Ioc M (2 * M), ‖α m‖ ^ 2) *
          Real.sqrt (∑ n ∈ Finset.Ioc N (2 * N), ‖β n‖ ^ 2) *
          (((a : ℝ) + (M : ℝ) * (N : ℝ)) ^ ((3 : ℝ) / 8)) *
          (((M : ℝ) + (N : ℝ)) ^ (((11 : ℝ) / 48) + ε))) := by
  classical
  intro ε hε
  obtain ⟨C_dfi, hC_dfi_pos, hDFI⟩ :=
    Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.1 (ε / 4) (by linarith)
  let C₁ : ℝ :=
    C_dfi * (10 : ℝ) ^ (ε / 4) * (4 : ℝ) ^ ((3 : ℝ) / 8) * (2 : ℝ) ^ ((11 : ℝ) / 48)
  refine ⟨max 1 C₁, lt_of_lt_of_le zero_lt_one (le_max_left 1 C₁), ?_⟩
  intro a M N α β ha hM hN
  have hM_r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hN_r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have ha_r : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  set S : ℝ := (M : ℝ) + (N : ℝ) with hS_def
  have hS_ge2 : (2 : ℝ) ≤ S := by linarith
  have hS_ge1 : (1 : ℝ) ≤ S := by linarith
  have hS_pos : (0 : ℝ) < S := by linarith
  have hMN_nonneg : (0 : ℝ) ≤ (M : ℝ) * (N : ℝ) := by positivity
  have haMN_pos : (0 : ℝ) < (a : ℝ) + (M : ℝ) * (N : ℝ) := by positivity
  set Lα : ℝ := Real.sqrt (∑ m ∈ Finset.Ioc M (2 * M), ‖α m‖ ^ 2)
  set Lβ : ℝ := Real.sqrt (∑ n ∈ Finset.Ioc N (2 * N), ‖β n‖ ^ 2)
  have hLα : 0 ≤ Lα := Real.sqrt_nonneg _
  have hLβ : 0 ≤ Lβ := Real.sqrt_nonneg _
  by_cases hbig : S ^ 3 < (a : ℝ)
  · have htriv := Conjectures.Goldbach.Dfi1997TheoremTwoAux.trivial_bilinear_bound a M N α β
    have hsqrtMN_le_S : Real.sqrt ((M : ℝ) * (N : ℝ)) ≤ S := by
      have hsq : (M : ℝ) * (N : ℝ) ≤ S ^ 2 := by
        rw [hS_def]
        nlinarith
      calc
        Real.sqrt ((M : ℝ) * (N : ℝ)) ≤ Real.sqrt (S ^ 2) := Real.sqrt_le_sqrt hsq
        _ = S := Real.sqrt_sq hS_pos.le
    have hS_le_aMN : S ≤ ((a : ℝ) + (M : ℝ) * (N : ℝ)) ^ ((3 : ℝ) / 8) := by
      have hS3 : S ^ 3 ≤ (a : ℝ) + (M : ℝ) * (N : ℝ) := by linarith
      have h1 : S ^ ((9 : ℝ) / 8) ≤ ((a : ℝ) + (M : ℝ) * (N : ℝ)) ^ ((3 : ℝ) / 8) := by
        have hpow : S ^ ((9 : ℝ) / 8) = (S ^ 3) ^ ((3 : ℝ) / 8) := by
          rw [← Real.rpow_natCast S 3, ← Real.rpow_mul hS_pos.le]
          norm_num
        rw [hpow]
        exact Real.rpow_le_rpow (by positivity) hS3 (by norm_num)
      have h2 : S ≤ S ^ ((9 : ℝ) / 8) := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hS_ge1 (show (1 : ℝ) ≤ (9 : ℝ) / 8 by norm_num)
      exact h2.trans h1
    have hS_pow_ge1 : (1 : ℝ) ≤ S ^ (((11 : ℝ) / 48) + ε) :=
      Real.one_le_rpow hS_ge1 (by linarith)
    have hcoef :
        Real.sqrt ((M : ℝ) * (N : ℝ)) ≤
          max 1 C₁ * (((a : ℝ) + (M : ℝ) * (N : ℝ)) ^ ((3 : ℝ) / 8)) *
            (S ^ (((11 : ℝ) / 48) + ε)) := by
      have hbase :
          Real.sqrt ((M : ℝ) * (N : ℝ)) ≤
            (((a : ℝ) + (M : ℝ) * (N : ℝ)) ^ ((3 : ℝ) / 8)) *
              (S ^ (((11 : ℝ) / 48) + ε)) := by
        calc
          Real.sqrt ((M : ℝ) * (N : ℝ)) ≤ S := hsqrtMN_le_S
          _ = S * 1 := by ring
          _ ≤ (((a : ℝ) + (M : ℝ) * (N : ℝ)) ^ ((3 : ℝ) / 8)) *
                (S ^ (((11 : ℝ) / 48) + ε)) :=
            mul_le_mul hS_le_aMN hS_pow_ge1 (by norm_num) (by positivity)
      calc
        Real.sqrt ((M : ℝ) * (N : ℝ))
          ≤ 1 * ((((a : ℝ) + (M : ℝ) * (N : ℝ)) ^ ((3 : ℝ) / 8)) *
              (S ^ (((11 : ℝ) / 48) + ε))) := by rwa [one_mul]
        _ ≤ max 1 C₁ * ((((a : ℝ) + (M : ℝ) * (N : ℝ)) ^ ((3 : ℝ) / 8)) *
              (S ^ (((11 : ℝ) / 48) + ε))) :=
            mul_le_mul_of_nonneg_right (le_max_left 1 C₁) (by positivity)
        _ = max 1 C₁ * (((a : ℝ) + (M : ℝ) * (N : ℝ)) ^ ((3 : ℝ) / 8)) *
              (S ^ (((11 : ℝ) / 48) + ε)) := by ring
    calc
      (letI := Classical.propDecidable;
        ‖∑ m ∈ Finset.Ioc M (2 * M),
            ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n : ℕ => Nat.Coprime m n),
              α m * β n *
                Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                  (((a * (m : ZMod n)⁻¹.val : ℕ) : ℝ) : ℂ) / (n : ℂ))‖)
        ≤ Real.sqrt ((M : ℝ) * (N : ℝ)) * Lα * Lβ := htriv
      _ ≤ (max 1 C₁ * (((a : ℝ) + (M : ℝ) * (N : ℝ)) ^ ((3 : ℝ) / 8)) *
            (S ^ (((11 : ℝ) / 48) + ε))) * Lα * Lβ := by
          have hLαβ : 0 ≤ Lα * Lβ := mul_nonneg hLα hLβ
          have := mul_le_mul_of_nonneg_right hcoef hLαβ
          linarith
      _ = max 1 C₁ * Lα * Lβ *
            (((a : ℝ) + (M : ℝ) * (N : ℝ)) ^ ((3 : ℝ) / 8)) *
            (S ^ (((11 : ℝ) / 48) + ε)) := by ring
  · have ha_le : (a : ℝ) ≤ S ^ 3 := le_of_not_gt hbig
    have hM2_ge1 : (1 : ℝ) ≤ ((2 * M : ℕ) : ℝ) := by
      push_cast
      linarith
    have hN2_ge1 : (1 : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by
      push_cast
      linarith
    have ha_ne : (a : ℤ) ≠ 0 := by omega
    have hbc := hDFI ((2 * M : ℕ) : ℝ) ((2 * N : ℕ) : ℝ) (a : ℤ) α β hM2_ge1 hN2_ge1 ha_ne
    have hflM := Conjectures.Goldbach.Dfi1997TheoremTwoAux.floor_two_mul_nat M
    have hflN := Conjectures.Goldbach.Dfi1997TheoremTwoAux.floor_two_mul_nat N
    rw [← Conjectures.Goldbach.Dfi1997TheoremTwoAux.sum_eq_bettin_chandee a M N α β] at hbc
    rw [hflM.1, hflM.2, hflN.1, hflN.2, Int.natAbs_natCast] at hbc
    have hM2 : ((2 * M : ℕ) : ℝ) = 2 * (M : ℝ) := by push_cast; ring
    have hN2 : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
    rw [hM2, hN2] at hbc
    have hadd_eq : 2 * (M : ℝ) + 2 * (N : ℝ) = 2 * S := by rw [hS_def]; ring
    have hmul_eq : (a : ℝ) + 2 * (M : ℝ) * (2 * (N : ℝ)) = (a : ℝ) + 4 * ((M : ℝ) * (N : ℝ)) := by
      ring
    rw [hadd_eq, hmul_eq] at hbc
    have h1_le : ((a : ℝ) + 4 * ((M : ℝ) * (N : ℝ))) ^ ((3 : ℝ) / 8) ≤
        (4 : ℝ) ^ ((3 : ℝ) / 8) * (((a : ℝ) + (M : ℝ) * (N : ℝ)) ^ ((3 : ℝ) / 8)) := by
      rw [← Real.mul_rpow (by norm_num) haMN_pos.le]
      exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    have h2_eq : (2 * S) ^ ((11 : ℝ) / 48) = (2 : ℝ) ^ ((11 : ℝ) / 48) * S ^ ((11 : ℝ) / 48) :=
      Real.mul_rpow (by norm_num) hS_pos.le
    have h3_le : (((a : ℝ) + 4 * ((M : ℝ) * (N : ℝ))) * (2 * S)) ^ (ε / 4) ≤
        (10 : ℝ) ^ (ε / 4) * S ^ ε := by
      have hMN_le_S3 : (M : ℝ) * (N : ℝ) ≤ S ^ 3 := by
        have hMN_le_S2 : (M : ℝ) * (N : ℝ) ≤ S ^ 2 := by
          rw [hS_def]
          nlinarith
        nlinarith [sq_nonneg S]
      have hprod_le : ((a : ℝ) + 4 * ((M : ℝ) * (N : ℝ))) * (2 * S) ≤ 10 * S ^ 4 := by
        have hsum_le : (a : ℝ) + 4 * ((M : ℝ) * (N : ℝ)) ≤ 5 * S ^ 3 := by linarith
        calc
          ((a : ℝ) + 4 * ((M : ℝ) * (N : ℝ))) * (2 * S)
            ≤ (5 * S ^ 3) * (2 * S) := mul_le_mul_of_nonneg_right hsum_le (by linarith)
          _ = 10 * S ^ 4 := by ring
      have hr : (10 * S ^ 4) ^ (ε / 4) = (10 : ℝ) ^ (ε / 4) * S ^ ε := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast S 4,
          ← Real.rpow_mul hS_pos.le]
        congr 2
        ring
      rw [← hr]
      exact Real.rpow_le_rpow (by positivity) hprod_le (by linarith)
    have hS_split : S ^ (((11 : ℝ) / 48) + ε) = S ^ ((11 : ℝ) / 48) * S ^ ε :=
      Real.rpow_add hS_pos ((11 : ℝ) / 48) ε
    have hcombine :
        C_dfi * (((a : ℝ) + 4 * ((M : ℝ) * (N : ℝ))) * (2 * S)) ^ (ε / 4) *
          Lα * Lβ *
          ((a : ℝ) + 4 * ((M : ℝ) * (N : ℝ))) ^ ((3 : ℝ) / 8) *
          (2 * S) ^ ((11 : ℝ) / 48) ≤
        C₁ * Lα * Lβ *
          (((a : ℝ) + (M : ℝ) * (N : ℝ)) ^ ((3 : ℝ) / 8)) *
          (S ^ (((11 : ℝ) / 48) + ε)) := by
      rw [h2_eq, hS_split]
      have hp1 :
          (((a : ℝ) + 4 * ((M : ℝ) * (N : ℝ))) * (2 * S)) ^ (ε / 4) *
            ((a : ℝ) + 4 * ((M : ℝ) * (N : ℝ))) ^ ((3 : ℝ) / 8) ≤
          ((10 : ℝ) ^ (ε / 4) * S ^ ε) *
            ((4 : ℝ) ^ ((3 : ℝ) / 8) * (((a : ℝ) + (M : ℝ) * (N : ℝ)) ^ ((3 : ℝ) / 8))) :=
        mul_le_mul h3_le h1_le (by positivity) (by positivity)
      have hrest : 0 ≤ C_dfi * Lα * Lβ * ((2 : ℝ) ^ ((11 : ℝ) / 48) * S ^ ((11 : ℝ) / 48)) := by
        positivity
      have hmul := mul_le_mul_of_nonneg_right hp1 hrest
      have hL :
          (((a : ℝ) + 4 * ((M : ℝ) * (N : ℝ))) * (2 * S)) ^ (ε / 4) *
            ((a : ℝ) + 4 * ((M : ℝ) * (N : ℝ))) ^ ((3 : ℝ) / 8) *
            (C_dfi * Lα * Lβ * ((2 : ℝ) ^ ((11 : ℝ) / 48) * S ^ ((11 : ℝ) / 48))) =
          C_dfi * (((a : ℝ) + 4 * ((M : ℝ) * (N : ℝ))) * (2 * S)) ^ (ε / 4) *
            Lα * Lβ *
            ((a : ℝ) + 4 * ((M : ℝ) * (N : ℝ))) ^ ((3 : ℝ) / 8) *
            ((2 : ℝ) ^ ((11 : ℝ) / 48) * S ^ ((11 : ℝ) / 48)) := by ring
      have hR :
          ((10 : ℝ) ^ (ε / 4) * S ^ ε) *
            ((4 : ℝ) ^ ((3 : ℝ) / 8) * (((a : ℝ) + (M : ℝ) * (N : ℝ)) ^ ((3 : ℝ) / 8))) *
            (C_dfi * Lα * Lβ * ((2 : ℝ) ^ ((11 : ℝ) / 48) * S ^ ((11 : ℝ) / 48))) =
          C₁ * Lα * Lβ *
            (((a : ℝ) + (M : ℝ) * (N : ℝ)) ^ ((3 : ℝ) / 8)) *
            (S ^ ((11 : ℝ) / 48) * S ^ ε) := by
        dsimp only [C₁]
        ring
      linarith
    have hC1_le :
        C₁ * Lα * Lβ *
          (((a : ℝ) + (M : ℝ) * (N : ℝ)) ^ ((3 : ℝ) / 8)) *
          (S ^ (((11 : ℝ) / 48) + ε)) ≤
        max 1 C₁ * Lα * Lβ *
          (((a : ℝ) + (M : ℝ) * (N : ℝ)) ^ ((3 : ℝ) / 8)) *
          (S ^ (((11 : ℝ) / 48) + ε)) := by
      have hnn : 0 ≤ Lα * Lβ * (((a : ℝ) + (M : ℝ) * (N : ℝ)) ^ ((3 : ℝ) / 8)) *
          (S ^ (((11 : ℝ) / 48) + ε)) := by positivity
      have := mul_le_mul_of_nonneg_right (le_max_right 1 C₁) hnn
      linarith
    exact (hbc.trans hcombine).trans hC1_le
