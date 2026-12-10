import Mathlib
import Main
import Conjectures.Goldbach.RedAMovingCutBoundaryDyadicExperiment.Helper
import Conjectures.Goldbach.RedAMovingCutBoundaryDyadicExperiment.Term2
import Conjectures.Goldbach.RedAMovingCutBoundaryDyadicExperiment.Term1Main

theorem Conjectures.Goldbach.RedAMovingCutBoundaryDyadicExperiment : (by
  classical
  exact
    let singularSeries := fun N : ℕ => (2 : ℝ) *
      (∏' p : ℕ, if p.Prime ∧ 2 < p then
        (1 : ℝ) - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
      (∏ p ∈ ((Finset.Icc 3 N).filter (fun p : ℕ => p.Prime ∧ p ∣ N)),
        ((p : ℝ) - 1) / ((p : ℝ) - 2))
    let discrepancy := fun (N j : ℕ) =>
      ∑ q ∈ ((Finset.Ico 1 N).filter (fun q => Nat.Coprime q N ∧ 2^j ≤ q ∧ q < 2^(j+1))),
        ∑ n ∈ ((Finset.Ico 1 N).filter (fun n =>
          N ^ (98 : ℕ) * q ^ (200 : ℕ) < (N - n) ^ (200 : ℕ) ∧
          (N - n) ^ (200 : ℕ) ≤ N ^ (99 : ℕ) * q ^ (200 : ℕ))),
          let m := N - n
          ((ArithmeticFunction.moebius q : ℤ) : ℝ) *
            ArithmeticFunction.vonMangoldt n *
            ((ArithmeticFunction.moebius m : ℤ) : ℝ) *
            Real.log ((q : ℝ) / (m : ℝ)) *
            ((if n % q = N % q then (1 : ℝ) else 0) - 1 / (Nat.totient q : ℝ))

    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → ∀ j : ℕ,
      |discrepancy N j| ≤ ε * (N : ℝ) / (Nat.log 2 N + 1 : ℝ)) := by
  intro _singularSeries _discrepancy ε hε
  have hGRH_prim : GoldbachQuasiRh.q7f (1 / 2 : ℝ) := by
    intro Q _ χ z hp hz0 hz1 hz
    exact (LFunction_eq_zero_re_of_isPrimitive Q χ hp z hz0 hz1 hz).le
  obtain ⟨C1, hC1, N1, hN1, hT1⟩ := RedAMovingCut.term1_mid_bound LFunction_eq_zero_re hGRH_prim
  obtain ⟨C2, hC2, hT2⟩ := RedAMovingCut.term2_mid_bound hGRH_prim
  let Ctot : ℝ := C1 + C2 + 20
  have hCtot : 1 ≤ Ctot := by dsimp [Ctot]; linarith
  let N_log : ℕ := Nat.ceil (Real.exp (336 / ε + 1))
  let N_pow : ℕ := Nat.ceil (((4 * Ctot / ε) * (10000 : ℝ) ^ (21 : ℕ)) ^ (1000 : ℕ))
  refine ⟨max N1 (max N_log N_pow), fun N hN _hEven j => ?_⟩
  have hNN1 : N1 ≤ N := (le_max_left _ _).trans hN
  have hNNlog : N_log ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hNNpow : N_pow ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hN1000 : 1000 ≤ N := hN1.trans hNN1
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hlogN2 : (2 : ℝ) ≤ Real.log (N : ℝ) := by
    have he2 : Real.exp 2 ≤ (N : ℝ) := by
      have he1 : Real.exp 1 < 3 := Real.exp_one_lt_three
      have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have hpos : 0 < Real.exp 1 := Real.exp_pos 1
      have hN1000r : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1000
      nlinarith
    have := Real.log_le_log (Real.exp_pos 2) he2
    rwa [Real.log_exp] at this
  have hlogN1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by linarith
  have hlogN0 : (0 : ℝ) < Real.log (N : ℝ) := by linarith
  have hcomb : |RedAMovingCut.discrepancyMod N j| ≤
      84 * (N : ℝ) / (Real.log (N : ℝ)) ^ 3 +
        Ctot * (N : ℝ) ^ (995 / 1000 : ℝ) * (Real.log (N : ℝ)) ^ 20 := by
    by_cases hbig : N ^ (200 : ℕ) ≤ N ^ (98 : ℕ) * (2 ^ j) ^ (200 : ℕ)
    · rw [RedAMovingCut.discrepancyMod_eq_zero_of_large_j hbig, abs_zero]
      positivity
    · push_neg at hbig
      by_cases hsmall : (2 ^ j) ^ (200 : ℕ) ≤ N ^ (96 : ℕ)
      · have hs := RedAMovingCut.abs_discrepancyMod_of_small_j (j := j) (by omega) hsmall
        have hpow : (N : ℝ) ^ (975 / 1000 : ℝ) ≤ (N : ℝ) ^ (995 / 1000 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1r (by norm_num)
        have hlp : (Real.log (N : ℝ)) ^ (3 : ℕ) ≤ (Real.log (N : ℝ)) ^ (20 : ℕ) :=
          pow_le_pow_right₀ hlogN1 (by norm_num)
        have hnn1 : 0 ≤ 84 * (N : ℝ) / (Real.log (N : ℝ)) ^ 3 := by positivity
        have h20 : (20 : ℝ) ≤ Ctot := by dsimp [Ctot]; linarith
        have hstep : 20 * (N : ℝ) ^ (975 / 1000 : ℝ) * (Real.log (N : ℝ)) ^ 3 ≤
            Ctot * (N : ℝ) ^ (995 / 1000 : ℝ) * (Real.log (N : ℝ)) ^ 20 := by
          gcongr
        linarith
      · push_neg at hsmall
        rw [RedAMovingCut.discrepancyMod_eq_sub]
        have h1 := hT1 N j hNN1 hbig
        have h2 := hT2 N j hN1000 hsmall hbig
        have hpow2 : (N : ℝ) ^ (96 / 100 : ℝ) ≤ (N : ℝ) ^ (995 / 1000 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1r (by norm_num)
        have hlp2 : (Real.log (N : ℝ)) ^ (2 : ℕ) ≤ (Real.log (N : ℝ)) ^ (20 : ℕ) :=
          pow_le_pow_right₀ hlogN1 (by norm_num)
        have h2' : C2 * (N : ℝ) ^ (96 / 100 : ℝ) * (Real.log (N : ℝ)) ^ 2 ≤
            C2 * (N : ℝ) ^ (995 / 1000 : ℝ) * (Real.log (N : ℝ)) ^ 20 := by
          gcongr
        have htri : |RedAMovingCut.term1 N j - RedAMovingCut.term2 N j| ≤
            |RedAMovingCut.term1 N j| + |RedAMovingCut.term2 N j| := abs_sub _ _
        have hnn : 0 ≤ (N : ℝ) ^ (995 / 1000 : ℝ) * (Real.log (N : ℝ)) ^ 20 := by positivity
        have hC_eq : C1 + C2 ≤ Ctot := by dsimp [Ctot]; linarith
        nlinarith
  -- Bound first term ≤ (ε / 4) * N / log N
  have hpart1 : 84 * (N : ℝ) / (Real.log (N : ℝ)) ^ 3 ≤ (ε / 4) * (N : ℝ) / Real.log (N : ℝ) := by
    have hN_ge_exp : Real.exp (336 / ε + 1) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hNNlog)
    have hlog_ge : 336 / ε + 1 ≤ Real.log (N : ℝ) := by
      have := Real.log_le_log (Real.exp_pos _) hN_ge_exp
      rwa [Real.log_exp] at this
    have hsq_ge : 336 / ε ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith
    have h336 : 336 ≤ (Real.log (N : ℝ)) ^ 2 * ε := (div_le_iff₀ hε).mp hsq_ge
    rw [div_le_div_iff₀ (by positivity) hlogN0]
    have hmul := mul_le_mul_of_nonneg_right h336 (mul_nonneg hN0.le hlogN0.le)
    have hL : 336 * ((N : ℝ) * Real.log (N : ℝ)) = 4 * (84 * (N : ℝ) * Real.log (N : ℝ)) := by ring
    have hR : (Real.log (N : ℝ)) ^ 2 * ε * ((N : ℝ) * Real.log (N : ℝ)) =
        4 * ((ε / 4) * (N : ℝ) * (Real.log (N : ℝ)) ^ 3) := by ring
    linarith
  -- Bound second term ≤ (ε / 4) * N / log N
  have hpart2 : Ctot * (N : ℝ) ^ (995 / 1000 : ℝ) * (Real.log (N : ℝ)) ^ 20 ≤
      (ε / 4) * (N : ℝ) / Real.log (N : ℝ) := by
    have hbase_nn : 0 ≤ (4 * Ctot / ε) * (10000 : ℝ) ^ (21 : ℕ) := by positivity
    have hN_ge_pow : ((4 * Ctot / ε) * (10000 : ℝ) ^ (21 : ℕ)) ^ (1000 : ℕ) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hNNpow)
    have hcoef_le : (4 * Ctot / ε) * (10000 : ℝ) ^ (21 : ℕ) ≤ (N : ℝ) ^ (1 / 1000 : ℝ) := by
      have h1 := Real.rpow_le_rpow (pow_nonneg hbase_nn 1000) hN_ge_pow (show (0 : ℝ) ≤ 1 / 1000 by norm_num)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_nn,
        show ((1000 : ℕ) : ℝ) * (1 / 1000 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
      exact h1
    have hlog_rpow : Real.log (N : ℝ) ≤ 10000 * (N : ℝ) ^ (1 / 10000 : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hN0 (1 / 10000 : ℝ))
      rw [Real.log_rpow hN0] at h1
      linarith
    have hlog21 : (Real.log (N : ℝ)) ^ (21 : ℕ) ≤
        (10000 : ℝ) ^ (21 : ℕ) * (N : ℝ) ^ (21 / 10000 : ℝ) := by
      calc
        (Real.log (N : ℝ)) ^ (21 : ℕ)
          ≤ (10000 * (N : ℝ) ^ (1 / 10000 : ℝ)) ^ (21 : ℕ) :=
            pow_le_pow_left₀ hlogN0.le hlog_rpow 21
        _ = (10000 : ℝ) ^ (21 : ℕ) * ((N : ℝ) ^ (1 / 10000 : ℝ)) ^ (21 : ℕ) := by ring
        _ = (10000 : ℝ) ^ (21 : ℕ) * (N : ℝ) ^ (21 / 10000 : ℝ) := by
            rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 10000 : ℝ)), ← Real.rpow_mul hN0.le,
              show (1 / 10000 : ℝ) * ((21 : ℕ) : ℝ) = (21 / 10000 : ℝ) by norm_num]
    have hprod_le : (4 * Ctot / ε) * (Real.log (N : ℝ)) ^ (21 : ℕ) ≤ (N : ℝ) ^ (5 / 1000 : ℝ) := by
      calc
        (4 * Ctot / ε) * (Real.log (N : ℝ)) ^ (21 : ℕ)
          ≤ (4 * Ctot / ε) * ((10000 : ℝ) ^ (21 : ℕ) * (N : ℝ) ^ (21 / 10000 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog21 (by positivity)
        _ = ((4 * Ctot / ε) * (10000 : ℝ) ^ (21 : ℕ)) * (N : ℝ) ^ (21 / 10000 : ℝ) := by ring
        _ ≤ (N : ℝ) ^ (1 / 1000 : ℝ) * (N : ℝ) ^ (21 / 10000 : ℝ) :=
            mul_le_mul_of_nonneg_right hcoef_le (Real.rpow_nonneg hN0.le _)
        _ = (N : ℝ) ^ (31 / 10000 : ℝ) := by
            rw [← Real.rpow_add hN0]; norm_num
        _ ≤ (N : ℝ) ^ (5 / 1000 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hN1r (by norm_num)
    rw [le_div_iff₀ hlogN0]
    have hNsplit : (N : ℝ) = (N : ℝ) ^ (995 / 1000 : ℝ) * (N : ℝ) ^ (5 / 1000 : ℝ) := by
      rw [← Real.rpow_add hN0]; norm_num
    have hmul : Ctot * (Real.log (N : ℝ)) ^ (21 : ℕ) ≤ (ε / 4) * (N : ℝ) ^ (5 / 1000 : ℝ) := by
      have h1 : (4 * Ctot / ε) * (Real.log (N : ℝ)) ^ (21 : ℕ) * (ε / 4) ≤
          (N : ℝ) ^ (5 / 1000 : ℝ) * (ε / 4) :=
        mul_le_mul_of_nonneg_right hprod_le (by positivity)
      have h2 : (4 * Ctot / ε) * (Real.log (N : ℝ)) ^ (21 : ℕ) * (ε / 4) =
          Ctot * (Real.log (N : ℝ)) ^ (21 : ℕ) := by
        field_simp [hε.ne']
      linarith
    calc
      Ctot * (N : ℝ) ^ (995 / 1000 : ℝ) * (Real.log (N : ℝ)) ^ 20 * Real.log (N : ℝ)
        = (N : ℝ) ^ (995 / 1000 : ℝ) * (Ctot * (Real.log (N : ℝ)) ^ (21 : ℕ)) := by ring
      _ ≤ (N : ℝ) ^ (995 / 1000 : ℝ) * ((ε / 4) * (N : ℝ) ^ (5 / 1000 : ℝ)) :=
          mul_le_mul_of_nonneg_left hmul (Real.rpow_nonneg hN0.le _)
      _ = (ε / 4) * ((N : ℝ) ^ (995 / 1000 : ℝ) * (N : ℝ) ^ (5 / 1000 : ℝ)) := by ring
      _ = (ε / 4) * (N : ℝ) := by rw [← hNsplit]
  -- Compare 2 * Real.log N with Nat.log 2 N + 1
  have hlog2 : (Nat.log 2 N : ℝ) + 1 ≤ 2 * Real.log (N : ℝ) := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    have hl2 : (2 / 3 : ℝ) < Real.log 2 := by
      have : Real.exp (2 / 3 : ℝ) < 2 := by
        have h3 : Real.exp (2 / 3 : ℝ) ^ 3 = Real.exp 2 := by
          rw [← Real.exp_nat_mul]; norm_num
        have he2 : Real.exp 2 < 8 := by
          have h1 := Real.exp_one_lt_d9
          have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          have hpos : 0 < Real.exp 1 := Real.exp_pos 1
          nlinarith
        nlinarith [sq_nonneg (Real.exp (2 / 3 : ℝ)), Real.exp_pos (2 / 3 : ℝ),
          show Real.exp (2 / 3 : ℝ) ^ 3 = Real.exp (2 / 3 : ℝ) * Real.exp (2 / 3 : ℝ) ^ 2 by ring]
      have h1 := Real.log_lt_log (Real.exp_pos _) this
      rwa [Real.log_exp] at h1
    have hnat : (Nat.log 2 N : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
      rwa [le_div_iff₀ (by linarith)]
    have hd : Real.log (N : ℝ) / Real.log 2 ≤ (3 / 2 : ℝ) * Real.log (N : ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have hfinal : (ε / 2) * (N : ℝ) / Real.log (N : ℝ) ≤ ε * (N : ℝ) / ((Nat.log 2 N : ℝ) + 1) := by
    have heq : (ε / 2) * (N : ℝ) / Real.log (N : ℝ) = ε * (N : ℝ) / (2 * Real.log (N : ℝ)) := by
      field_simp [hlogN0.ne']
    rw [heq]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hlog2
  change |RedAMovingCut.discrepancyMod N j| ≤ ε * (N : ℝ) / ((Nat.log 2 N : ℝ) + 1)
  have hsum_eps : (ε / 4) * (N : ℝ) / Real.log (N : ℝ) + (ε / 4) * (N : ℝ) / Real.log (N : ℝ) =
      (ε / 2) * (N : ℝ) / Real.log (N : ℝ) := by ring
  linarith
