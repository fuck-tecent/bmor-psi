import Conjectures.Goldbach.Maynard2015ExponentialClusterGapBound.AdmissiblePrimes
import Conjectures.Goldbach.Maynard2015ExponentialClusterGapBound.SharpWeight1D
import Conjectures.Goldbach.Maynard2015ExponentialClusterGapBound.SharpQuadS1
import Conjectures.Goldbach.Maynard2015ExponentialClusterGapBound.SharpQuadS2
import Conjectures.Goldbach.Maynard2015ExponentialClusterGapBound.SimplexConcentration

/-!
Assembles the Maynard (2015) Theorem 1.1 exponential cluster-gap bound from GRH in AP
and RH Schoenfeld psi bounds.
-/

open Finset BigOperators TZPS

namespace MaynardExpCluster

private lemma exists_X_poly_log_le' (M α : ℝ) (hα : 0 < α) (E : ℕ) :
    ∃ X0 : ℕ, 100 ≤ X0 ∧ ∀ X : ℕ, X0 ≤ X → M * (Real.log (X : ℝ)) ^ E ≤ (X : ℝ) ^ α := by
  set t : ℝ := α / (2 * ((E + 1 : ℕ) : ℝ))
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  set B : ℝ := max 1 (|M| * (1 / t) ^ E)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  obtain ⟨N0, hN0⟩ := exists_nat_gt (B ^ (2 / α))
  refine ⟨max N0 100, le_max_right _ _, fun X hX => ?_⟩
  have hX100 : 100 ≤ X := le_trans (le_max_right _ _) hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
  have hlog_le : Real.log (X : ℝ) ≤ (1 / t) * (X : ℝ) ^ t := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos t)
    rw [Real.log_rpow hX_pos] at h1
    have h2 : t * Real.log (X : ℝ) ≤ (X : ℝ) ^ t := by linarith
    have hm := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr ht_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ ht_pos.ne', one_mul, ← one_div] at hm
    exact hm
  have hpow_le : (Real.log (X : ℝ)) ^ E ≤ (1 / t) ^ E * (X : ℝ) ^ (α / 2) := by
    have h1 := pow_le_pow_left₀ hlogX_nn hlog_le E
    rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ t) E, ← Real.rpow_mul hX_pos.le] at h1
    have hEt : t * (E : ℝ) ≤ α / 2 := by
      dsimp only [t]
      have hE_le : (E : ℝ) ≤ ((E + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ E
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 hEt) (by positivity))
  have hB_le_X : B ≤ (X : ℝ) ^ (α / 2) := by
    have hN_le : B ^ (2 / α) ≤ (X : ℝ) :=
      le_trans hN0.le (by exact_mod_cast le_trans (le_max_left _ _) hX)
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hB_pos.le _) hN_le (show 0 ≤ α / 2 by positivity)
    rw [← Real.rpow_mul hB_pos.le, show (2 / α) * (α / 2) = 1 by field_simp [hα.ne'], Real.rpow_one] at h1
    exact h1
  have hM_le : M * (Real.log (X : ℝ)) ^ E ≤ |M| * (Real.log (X : ℝ)) ^ E :=
    mul_le_mul_of_nonneg_right (le_abs_self M) (pow_nonneg hlogX_nn E)
  have hstep : |M| * (Real.log (X : ℝ)) ^ E ≤ (X : ℝ) ^ (α / 2) * (X : ℝ) ^ (α / 2) := by
    have h1 := mul_le_mul_of_nonneg_left hpow_le (abs_nonneg M)
    have h2 : |M| * ((1 / t) ^ E * (X : ℝ) ^ (α / 2)) = (|M| * (1 / t) ^ E) * (X : ℝ) ^ (α / 2) := by ring
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hB_le_X) (Real.rpow_nonneg hX_pos.le _))
  rw [← Real.rpow_add hX_pos, show α / 2 + α / 2 = α by ring] at hstep
  exact hM_le.trans hstep

private lemma exp_neg_le_inv_100A {A : ℝ} (hA : 24 ≤ A) :
    Real.exp (-A) ≤ 1 / (100 * A) := by
  have hA0 : 0 < A := by linarith
  have h1 : A / 5 ≤ Real.exp (A / 5) := by linarith [Real.add_one_le_exp (A / 5)]
  have h5 : (A / 5) ^ 5 ≤ Real.exp A := by
    have hp := pow_le_pow_left₀ (by positivity) h1 5
    rw [← Real.exp_nat_mul] at hp
    have heq : ((5 : ℕ) : ℝ) * (A / 5) = A := by push_cast; ring
    rwa [heq] at hp
  have hbig : 100 * A ≤ (A / 5) ^ 5 := by
    have hA4 : (331776 : ℝ) ≤ A ^ 4 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 24) hA 4
      norm_num at this; exact this
    have hre : (A / 5) ^ 5 = A * (A ^ 4 / 3125) := by ring
    rw [hre]; nlinarith
  have hexp_ge : 100 * A ≤ Real.exp A := hbig.trans h5
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) hexp_ge

private lemma pigeonhole_primes {K m : ℕ} (T : Finset ℕ) (h : Fin K → ℕ) (w : ℕ → ℝ)
    (hw_nn : ∀ n ∈ T, 0 ≤ w n)
    (hlt : (m : ℝ) * (∑ n ∈ T, w n) <
      ∑ j : Fin K, ∑ n ∈ T.filter (fun n => (n + h j).Prime), w n) :
    ∃ n ∈ T, m + 1 ≤ (Finset.univ.filter (fun j : Fin K => (n + h j).Prime)).card := by
  have hrhs : (∑ j : Fin K, ∑ n ∈ T.filter (fun n => (n + h j).Prime), w n) =
      ∑ n ∈ T, (((Finset.univ.filter (fun j : Fin K => (n + h j).Prime)).card : ℝ)) * w n := by
    have h1 : ∀ j : Fin K, (∑ n ∈ T.filter (fun n => (n + h j).Prime), w n) =
        ∑ n ∈ T, if (n + h j).Prime then w n else 0 := fun j => Finset.sum_filter _ _
    rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hrhs] at hlt
  by_contra hnone; push Not at hnone
  have hle : (∑ n ∈ T, (((Finset.univ.filter (fun j : Fin K => (n + h j).Prime)).card : ℝ)) * w n) ≤
      (m : ℝ) * (∑ n ∈ T, w n) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have hcard : (Finset.univ.filter (fun j : Fin K => (n + h j).Prime)).card ≤ m := Nat.lt_succ_iff.mp (hnone n hn)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hw_nn n hn)
  linarith

private lemma main_term_ratio_bound
    (m K : ℕ) (hm : 1 ≤ m) (hK : 1 ≤ K)
    (A B L W phiW X ε I1 J1 : ℝ)
    (hAdef : A = 4 * (m : ℝ) + 20)
    (hBdef : B = A * (K : ℝ))
    (hεdef : ε = 1 / (40 * A))
    (hWpos : 0 < W) (hphiWpos : 0 < phiW) (hXpos : 0 < X)
    (hLpos : 0 < L) (hIpos : 0 < I1) (hlog3Xpos : 0 < Real.log (3 * X))
    (hLratio : (1 / 4 - 1 / (50 * (m : ℝ))) * Real.log (3 * X) ≤ L)
    (hIhi : I1 ≤ (1 + ε) * (phiW / W) * L * (1 - 1 / Real.exp A) / B)
    (hJlo : (1 - ε) * (phiW / W) * L * A / B ≤ J1) :
    ((m : ℝ) + 1) * Real.log (3 * X) * ((1 + ε) * (X / W) * I1 ^ K) ≤
      (K : ℝ) * ((1 - ε) * (1 - ε) * (X / phiW) * J1 ^ 2 * I1 ^ (K - 1)) := by
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hApos : 0 < A := by linarith only [hAdef, hmR]
  have hBpos : 0 < B := by rw [hBdef]; positivity
  have hε0 : 0 < ε := by rw [hεdef]; positivity
  have hε1 : ε ≤ 1 / 4 := by
    rw [hεdef, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hAdef, hmR]
  have h1mε : 0 ≤ 1 - ε := by linarith only [hε1]
  have hcWpos : 0 < phiW / W := div_pos hphiWpos hWpos
  have hJ2_lo : ((1 - ε) * (phiW / W) * L * A / B) ^ 2 ≤ J1 ^ 2 :=
    pow_le_pow_left₀ (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h1mε hcWpos.le) hLpos.le) hApos.le) hBpos.le) hJlo 2
  have hI_hi' : I1 ≤ (1 + ε) * (phiW / W) * L / B := by
    have h1 : 1 - 1 / Real.exp A ≤ 1 := by linarith [show (0 : ℝ) < 1 / Real.exp A by positivity]
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (1 + ε) * (phiW / W) * L)
    exact hIhi.trans (div_le_div_of_nonneg_right (by linarith only [h2]) hBpos.le)
  have hIk : I1 ^ K = I1 ^ (K - 1) * I1 := by
    have h1 : K = (K - 1) + 1 := by omega
    conv_lhs => rw [h1, pow_succ]
  have hratio_main : ((1 - ε) ^ 4 / (1 + ε) ^ 2) * A * L * ((1 + ε) * (X / W) * I1 ^ K) ≤
      (K : ℝ) * ((1 - ε) * (1 - ε) * (X / phiW) * J1 ^ 2 * I1 ^ (K - 1)) := by
    rw [hIk]
    have hfact_pos : 0 < X * I1 ^ (K - 1) := mul_pos hXpos (pow_pos hIpos _)
    have hcore : ((1 - ε) ^ 4 / (1 + ε) ^ 2) * A * L * ((1 + ε) * (1 / W) * I1) ≤
        (K : ℝ) * ((1 - ε) * (1 - ε) * (1 / phiW) * J1 ^ 2) := by
      have hstep1 : ((1 - ε) ^ 4 / (1 + ε) ^ 2) * A * L * ((1 + ε) * (1 / W) * I1) ≤
          ((1 - ε) ^ 4 / (1 + ε) ^ 2) * A * L * ((1 + ε) * (1 / W) * ((1 + ε) * (phiW / W) * L / B)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hI_hi' (by positivity)) (by positivity)
      have hstep2 : (K : ℝ) * ((1 - ε) * (1 - ε) * (1 / phiW) * (((1 - ε) * (phiW / W) * L * A / B) ^ 2)) ≤
          (K : ℝ) * ((1 - ε) * (1 - ε) * (1 / phiW) * J1 ^ 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hJ2_lo (mul_nonneg (mul_nonneg h1mε h1mε) (by positivity))) hKR.le
      have heq : ((1 - ε) ^ 4 / (1 + ε) ^ 2) * A * L * ((1 + ε) * (1 / W) * ((1 + ε) * (phiW / W) * L / B)) =
          (K : ℝ) * ((1 - ε) * (1 - ε) * (1 / phiW) * (((1 - ε) * (phiW / W) * L * A / B) ^ 2)) := by
        rw [hBdef]
        have h1e : 1 + ε ≠ 0 := by linarith only [hε0]
        field_simp [h1e, hWpos.ne', hphiWpos.ne', hApos.ne', hKR.ne']
      linarith only [hstep1, hstep2, heq]
    have hm' := mul_le_mul_of_nonneg_right hcore hfact_pos.le
    have hre1 : ((1 - ε) ^ 4 / (1 + ε) ^ 2) * A * L * ((1 + ε) * (1 / W) * I1) * (X * I1 ^ (K - 1)) =
        ((1 - ε) ^ 4 / (1 + ε) ^ 2) * A * L * ((1 + ε) * (X / W) * (I1 ^ (K - 1) * I1)) := by ring
    have hre2 : (K : ℝ) * ((1 - ε) * (1 - ε) * (1 / phiW) * J1 ^ 2) * (X * I1 ^ (K - 1)) =
        (K : ℝ) * ((1 - ε) * (1 - ε) * (X / phiW) * J1 ^ 2 * I1 ^ (K - 1)) := by ring
    linarith only [hm', hre1, hre2]
  have h6eps : 1 - 6 * ε ≤ (1 - ε) ^ 4 / (1 + ε) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [hε0, sq_nonneg ε]
  have h6epsA : 4 * (m : ℝ) + 19 ≤ ((1 - ε) ^ 4 / (1 + ε) ^ 2) * A := by
    have h1 : (1 - 6 * ε) * A = A - 3 / 20 := by rw [hεdef]; field_simp [hApos.ne']; ring
    have h2 := mul_le_mul_of_nonneg_right h6eps hApos.le
    linarith only [h1, h2, hAdef]
  have hconst : ((m : ℝ) + 1) * Real.log (3 * X) ≤ ((1 - ε) ^ 4 / (1 + ε) ^ 2) * A * L := by
    have h1 : (m : ℝ) + 1 ≤ (4 * (m : ℝ) + 19) * (1 / 4 - 1 / (50 * (m : ℝ))) := by
      have heq : (4 * (m : ℝ) + 19) * (1 / 4 - 1 / (50 * (m : ℝ))) =
          (m : ℝ) + 19 / 4 - 2 / 25 - 19 / (50 * (m : ℝ)) := by
        field_simp [show (m : ℝ) ≠ 0 by linarith only [hmR]]; ring
      have hinv : 19 / (50 * (m : ℝ)) ≤ 19 / 50 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hmR])
      linarith only [heq, hinv]
    have h14_nn : 0 ≤ 1 / 4 - 1 / (50 * (m : ℝ)) := by
      have : 1 / (50 * (m : ℝ)) ≤ 1 / 50 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hmR])
      linarith only [this]
    have h2 := mul_le_mul h6epsA hLratio (mul_nonneg h14_nn hlog3Xpos.le) (by positivity)
    have h3 := mul_le_mul_of_nonneg_right h1 hlog3Xpos.le
    linarith only [h2, h3, show (4 * (m : ℝ) + 19) * ((1 / 4 - 1 / (50 * (m : ℝ))) * Real.log (3 * X)) =
      (4 * (m : ℝ) + 19) * (1 / 4 - 1 / (50 * (m : ℝ))) * Real.log (3 * X) by ring]
  exact (mul_le_mul_of_nonneg_right hconst (by positivity)).trans hratio_main

private lemma error_absorption_core
    (m K W R X : ℕ) (C_grh C0 α γ cI M1 TB_card : ℝ)
    (hKpos : 0 < K) (hWpos : 1 ≤ W) (hR1 : 1 ≤ R) (hRX : R < X) (hX1000 : 1000 ≤ X)
    (hCgrh : 0 < C_grh) (hC0 : 1 ≤ C0) (h2α : 2 * α + 1 / 2 + γ = 1) (hcIpos : 0 < cI)
    (hRle : (R : ℝ) ≤ (X : ℝ) ^ α)
    (hTBnn : 0 ≤ TB_card) (hTBle : TB_card ≤ (R : ℝ) * (Real.log (R : ℝ) + 1) ^ K)
    (hM1ge : cI ^ K * ((X : ℝ) / (W : ℝ)) ≤ M1)
    (hasymp : ((32 * (K : ℝ) * (1 + 2 * C_grh + 4) + 12 * (m : ℝ)) * (W : ℝ) *
        (1 + C0 + Real.log (6 * (W : ℝ))) ^ (6 * K + 3) / cI ^ K) *
        (Real.log (X : ℝ)) ^ (6 * K + 3) ≤ (X : ℝ) ^ γ) :
    let B_lam : ℝ := (Real.log (R : ℝ) + C0) ^ (2 * K)
    let E1 : ℝ := 3 * TB_card ^ 2 * B_lam ^ 2
    let E2 : ℝ := TB_card ^ 2 * B_lam ^ 2 *
      (1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W : ℝ) * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2 +
        4 * Real.sqrt (3 * (X : ℝ)) * (Real.log (3 * (X : ℝ))) ^ 2)
    (K : ℝ) * E2 + (m : ℝ) * Real.log (3 * (X : ℝ)) * E1 < Real.log (3 * (X : ℝ)) * M1 := by
  intro B_lam E1 E2
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
  have hW1 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hWpos
  have hWposR : (0 : ℝ) < (W : ℝ) := by linarith only [hW1]
  have hR1R : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
  have hX1000R : (1000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1000
  have hX1R : (1 : ℝ) ≤ (X : ℝ) := by linarith only [hX1000R]
  have hXposR : (0 : ℝ) < (X : ℝ) := by linarith only [hX1R]
  have hRXR : (R : ℝ) ≤ (X : ℝ) := by exact_mod_cast hRX.le
  have hlogR_nn : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg hR1R
  have hlogX_ge1 : 1 ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp 1 ≤ (X : ℝ) := by linarith only [Real.exp_one_lt_d9, hX1000R]
    exact (Real.le_log_iff_exp_le hXposR).mpr h1
  have hL_le_logX : Real.log (R : ℝ) ≤ Real.log (X : ℝ) := Real.log_le_log (by linarith only [hR1R]) hRXR
  set Pbase : ℝ := 1 + C0 + Real.log (6 * (W : ℝ))
  have h6W_nn : 0 ≤ Real.log (6 * (W : ℝ)) := Real.log_nonneg (by linarith only [hW1])
  have hPbase_ge1 : 1 ≤ Pbase := by dsimp only [Pbase]; linarith only [hC0, h6W_nn]
  have hTB_B_sq : TB_card ^ 2 * B_lam ^ 2 ≤ (X : ℝ) ^ (2 * α) * (Pbase * Real.log (X : ℝ)) ^ (6 * K) := by
    have hbase1 : Real.log (R : ℝ) + 1 ≤ Pbase * Real.log (X : ℝ) := by
      dsimp only [Pbase]; nlinarith only [hL_le_logX, hC0, h6W_nn, hlogX_ge1]
    have hTB' : TB_card ≤ (X : ℝ) ^ α * (Pbase * Real.log (X : ℝ)) ^ K :=
      hTBle.trans (mul_le_mul hRle (pow_le_pow_left₀ (by linarith only [hlogR_nn]) hbase1 K)
        (by positivity) (Real.rpow_nonneg hXposR.le α))
    have hbase2 : Real.log (R : ℝ) + C0 ≤ Pbase * Real.log (X : ℝ) := by
      dsimp only [Pbase]; nlinarith only [hL_le_logX, hC0, h6W_nn, hlogX_ge1]
    have h1sq := pow_le_pow_left₀ hTBnn hTB' 2
    have h2sq := pow_le_pow_left₀ (by linarith only [hlogR_nn, hC0]) hbase2 (4 * K)
    rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ α) 2, ← Real.rpow_mul hXposR.le] at h1sq
    have hα2 : α * ((2 : ℕ) : ℝ) = 2 * α := by push_cast; ring
    rw [hα2] at h1sq
    have hBlam_sq : B_lam ^ 2 = (Real.log (R : ℝ) + C0) ^ (4 * K) := by
      dsimp only [B_lam]; rw [← pow_mul]; congr 1; ring
    rw [hBlam_sq]
    refine (mul_le_mul h1sq h2sq (by positivity) (by positivity)).trans_eq ?_
    rw [← pow_mul, mul_assoc, ← pow_add]; congr 2; ring
  have hsqrt_le : Real.sqrt (3 * (X : ℝ)) ≤ 2 * (X : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : Real.sqrt (3 * (X : ℝ)) ≤ Real.sqrt (4 * (X : ℝ)) := Real.sqrt_le_sqrt (by linarith only [hXposR])
    have h2 : Real.sqrt (4 * (X : ℝ)) = 2 * (X : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_mul (by norm_num),
          show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
          Real.sqrt_eq_rpow]
    exact h1.trans_eq h2
  have hlog_big_le : Real.log (6 * (W : ℝ) * (R : ℝ) ^ 2 * (X : ℝ)) ≤ 4 * Pbase * Real.log (X : ℝ) := by
    have h1 : 6 * (W : ℝ) * (R : ℝ) ^ 2 * (X : ℝ) ≤ 6 * (W : ℝ) * (X : ℝ) ^ 3 := by
      have hsq := pow_le_pow_left₀ (by linarith only [hR1R]) hRXR 2
      have hm := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 6 * (W : ℝ) * (X : ℝ))
      linarith only [hm,
        show 6 * (W : ℝ) * (X : ℝ) * (R : ℝ) ^ 2 = 6 * (W : ℝ) * (R : ℝ) ^ 2 * (X : ℝ) by ring,
        show 6 * (W : ℝ) * (X : ℝ) * (X : ℝ) ^ 2 = 6 * (W : ℝ) * (X : ℝ) ^ 3 by ring]
    have h2 : Real.log (6 * (W : ℝ) * (R : ℝ) ^ 2 * (X : ℝ)) ≤ Real.log (6 * (W : ℝ)) + 3 * Real.log (X : ℝ) :=
      (Real.log_le_log (by positivity) h1).trans_eq (by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring)
    have h6W_le : Real.log (6 * (W : ℝ)) ≤ Pbase * Real.log (X : ℝ) := by
      have h0 : Real.log (6 * (W : ℝ)) ≤ Pbase := by dsimp only [Pbase]; linarith only [hC0]
      nlinarith only [h0, hPbase_ge1, hlogX_ge1]
    nlinarith only [h2, h6W_le, hPbase_ge1, hlogX_ge1]
  have hWR1 : (1 : ℝ) ≤ (W : ℝ) * (R : ℝ) ^ 2 := by
    have hR2 : (1 : ℝ) ≤ (R : ℝ) ^ 2 := one_le_pow₀ hR1R
    nlinarith only [hW1, hR2]
  have hlog3X_le : Real.log (3 * (X : ℝ)) ≤ 4 * Pbase * Real.log (X : ℝ) := by
    have h1 : 3 * (X : ℝ) ≤ 6 * (W : ℝ) * (R : ℝ) ^ 2 * (X : ℝ) := by nlinarith only [hWR1, hXposR]
    exact (Real.log_le_log (by positivity) h1).trans hlog_big_le
  have hfac_le : 1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W : ℝ) * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2 +
        4 * Real.sqrt (3 * (X : ℝ)) * (Real.log (3 * (X : ℝ))) ^ 2 ≤
      32 * (1 + 2 * C_grh + 4) * (X : ℝ) ^ (1 / 2 : ℝ) * Pbase ^ 2 * (Real.log (X : ℝ)) ^ 2 := by
    have hsq1 := pow_le_pow_left₀ (Real.log_nonneg (by nlinarith only [hWR1, hX1R])) hlog_big_le 2
    have hsq2 := pow_le_pow_left₀ (Real.log_nonneg (by linarith only [hX1R])) hlog3X_le 2
    have hX12 : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hX1R (by norm_num)
    have hP2 : (1 : ℝ) ≤ Pbase ^ 2 := one_le_pow₀ hPbase_ge1
    have hL2 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 := one_le_pow₀ hlogX_ge1
    have hPL2 : (1 : ℝ) ≤ Pbase ^ 2 * (Real.log (X : ℝ)) ^ 2 := by nlinarith only [hP2, hL2]
    have h1le : (1 : ℝ) ≤ 32 * (X : ℝ) ^ (1 / 2 : ℝ) * Pbase ^ 2 * (Real.log (X : ℝ)) ^ 2 := by
      nlinarith only [hX12, hPL2]
    have ht1 := mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_le (by positivity : 0 ≤ 2 * C_grh)) hsq1 (sq_nonneg _) (by positivity)
    have ht2 := mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num : (0 : ℝ) ≤ 4)) hsq2 (sq_nonneg _) (by positivity)
    have hre : (4 * Pbase * Real.log (X : ℝ)) ^ 2 = 16 * Pbase ^ 2 * (Real.log (X : ℝ)) ^ 2 := by ring
    rw [hre] at ht1 ht2; linarith only [h1le, ht1, ht2]
  have hE2_le : (K : ℝ) * E2 ≤
      32 * (K : ℝ) * (1 + 2 * C_grh + 4) * (X : ℝ) ^ (2 * α + 1 / 2) *
        Pbase ^ (6 * K + 3) * (Real.log (X : ℝ)) ^ (6 * K + 3) := by
    have hm := mul_le_mul hTB_B_sq hfac_le (by positivity) (by positivity)
    have hmK := mul_le_mul_of_nonneg_left hm hKR.le
    rw [mul_pow] at hmK
    have hP1 : Pbase ^ (6 * K + 2) ≤ Pbase ^ (6 * K + 3) := pow_le_pow_right₀ hPbase_ge1 (by omega)
    have hL1 : (Real.log (X : ℝ)) ^ (6 * K + 2) ≤ (Real.log (X : ℝ)) ^ (6 * K + 3) := pow_le_pow_right₀ hlogX_ge1 (by omega)
    have hPL := mul_le_mul hP1 hL1 (by positivity) (by positivity)
    have hXeq : (X : ℝ) ^ (2 * α) * (X : ℝ) ^ (1 / 2 : ℝ) = (X : ℝ) ^ (2 * α + 1 / 2) := (Real.rpow_add hXposR _ _).symm
    have hre : (K : ℝ) * ((X : ℝ) ^ (2 * α) * (Pbase ^ (6 * K) * Real.log (X : ℝ) ^ (6 * K)) *
          (32 * (1 + 2 * C_grh + 4) * (X : ℝ) ^ (1 / 2 : ℝ) * Pbase ^ 2 * Real.log (X : ℝ) ^ 2)) =
        32 * (K : ℝ) * (1 + 2 * C_grh + 4) * ((X : ℝ) ^ (2 * α) * (X : ℝ) ^ (1 / 2 : ℝ)) *
          (Pbase ^ (6 * K + 2) * Real.log (X : ℝ) ^ (6 * K + 2)) := by
      rw [pow_add, pow_add]; ring
    rw [hre, hXeq] at hmK
    have hmPL := mul_le_mul_of_nonneg_left hPL (by positivity : 0 ≤ 32 * (K : ℝ) * (1 + 2 * C_grh + 4) * (X : ℝ) ^ (2 * α + 1 / 2))
    linarith only [hmK, hmPL,
      show 32 * (K : ℝ) * (1 + 2 * C_grh + 4) * (X : ℝ) ^ (2 * α + 1 / 2) *
          (Pbase ^ (6 * K + 3) * Real.log (X : ℝ) ^ (6 * K + 3)) =
        32 * (K : ℝ) * (1 + 2 * C_grh + 4) * (X : ℝ) ^ (2 * α + 1 / 2) *
          Pbase ^ (6 * K + 3) * Real.log (X : ℝ) ^ (6 * K + 3) by ring]
  have hE1_le : (m : ℝ) * Real.log (3 * (X : ℝ)) * E1 ≤
      12 * (m : ℝ) * (X : ℝ) ^ (2 * α + 1 / 2) *
        Pbase ^ (6 * K + 3) * (Real.log (X : ℝ)) ^ (6 * K + 3) := by
    have hm1 := mul_le_mul hlog3X_le hTB_B_sq (by positivity) (by positivity)
    have hm2 := mul_le_mul_of_nonneg_left hm1 (show 0 ≤ 3 * (m : ℝ) by positivity)
    rw [mul_pow] at hm2
    have hX12 : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hX1R (by norm_num)
    have hXle : (X : ℝ) ^ (2 * α) ≤ (X : ℝ) ^ (2 * α + 1 / 2) := by
      rw [Real.rpow_add hXposR]; nlinarith only [hX12, Real.rpow_nonneg hXposR.le (2 * α)]
    have hP1 : Pbase ^ (6 * K + 1) ≤ Pbase ^ (6 * K + 3) := pow_le_pow_right₀ hPbase_ge1 (by omega)
    have hL1 : (Real.log (X : ℝ)) ^ (6 * K + 1) ≤ (Real.log (X : ℝ)) ^ (6 * K + 3) := pow_le_pow_right₀ hlogX_ge1 (by omega)
    have hre1 : (m : ℝ) * Real.log (3 * (X : ℝ)) * E1 =
        3 * (m : ℝ) * (Real.log (3 * (X : ℝ)) * (TB_card ^ 2 * B_lam ^ 2)) := by
      dsimp only [E1]; ring
    have hre2 : 3 * (m : ℝ) * (4 * Pbase * Real.log (X : ℝ) * ((X : ℝ) ^ (2 * α) * (Pbase ^ (6 * K) * Real.log (X : ℝ) ^ (6 * K)))) =
        12 * (m : ℝ) * (X : ℝ) ^ (2 * α) * (Pbase ^ (6 * K + 1) * Real.log (X : ℝ) ^ (6 * K + 1)) := by
      rw [pow_succ, pow_succ]; ring
    rw [hre1]; rw [hre2] at hm2
    have hcomb := mul_le_mul hXle (mul_le_mul hP1 hL1 (by positivity) (by positivity)) (by positivity) (by positivity)
    have h12 := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 12 * (m : ℝ))
    linarith only [hm2, h12,
      show 12 * (m : ℝ) * ((X : ℝ) ^ (2 * α + 1 / 2) * (Pbase ^ (6 * K + 3) * Real.log (X : ℝ) ^ (6 * K + 3))) =
        12 * (m : ℝ) * (X : ℝ) ^ (2 * α + 1 / 2) * Pbase ^ (6 * K + 3) * Real.log (X : ℝ) ^ (6 * K + 3) by ring]
  have hsum_err : (K : ℝ) * E2 + (m : ℝ) * Real.log (3 * (X : ℝ)) * E1 ≤
      (32 * (K : ℝ) * (1 + 2 * C_grh + 4) + 12 * (m : ℝ)) * (X : ℝ) ^ (2 * α + 1 / 2) *
        Pbase ^ (6 * K + 3) * (Real.log (X : ℝ)) ^ (6 * K + 3) := by linarith only [hE2_le, hE1_le]
  have hkill : (32 * (K : ℝ) * (1 + 2 * C_grh + 4) + 12 * (m : ℝ)) * Pbase ^ (6 * K + 3) *
        (Real.log (X : ℝ)) ^ (6 * K + 3) ≤ (cI ^ K / (W : ℝ)) * (X : ℝ) ^ γ := by
    have hm := mul_le_mul_of_nonneg_left hasymp (div_nonneg (pow_nonneg hcIpos.le K) hWposR.le)
    have heq : (cI ^ K / (W : ℝ)) * (((32 * (K : ℝ) * (1 + 2 * C_grh + 4) + 12 * (m : ℝ)) * (W : ℝ) *
          Pbase ^ (6 * K + 3) / cI ^ K) * (Real.log (X : ℝ)) ^ (6 * K + 3)) =
        (32 * (K : ℝ) * (1 + 2 * C_grh + 4) + 12 * (m : ℝ)) * Pbase ^ (6 * K + 3) * (Real.log (X : ℝ)) ^ (6 * K + 3) := by
      field_simp [hWposR.ne', (pow_pos hcIpos K).ne']
    linarith only [hm, heq]
  have htot : (K : ℝ) * E2 + (m : ℝ) * Real.log (3 * (X : ℝ)) * E1 ≤ cI ^ K * ((X : ℝ) / (W : ℝ)) := by
    have hm := mul_le_mul_of_nonneg_left hkill (Real.rpow_nonneg hXposR.le (2 * α + 1 / 2))
    have hXX : (X : ℝ) ^ (2 * α + 1 / 2) * (X : ℝ) ^ γ = (X : ℝ) := by
      rw [← Real.rpow_add hXposR, h2α, Real.rpow_one]
    have hre1 : (X : ℝ) ^ (2 * α + 1 / 2) * ((32 * (K : ℝ) * (1 + 2 * C_grh + 4) + 12 * (m : ℝ)) *
          Pbase ^ (6 * K + 3) * Real.log (X : ℝ) ^ (6 * K + 3)) =
        (32 * (K : ℝ) * (1 + 2 * C_grh + 4) + 12 * (m : ℝ)) * (X : ℝ) ^ (2 * α + 1 / 2) *
          Pbase ^ (6 * K + 3) * Real.log (X : ℝ) ^ (6 * K + 3) := by ring
    have hre2 : (X : ℝ) ^ (2 * α + 1 / 2) * (cI ^ K / (W : ℝ) * (X : ℝ) ^ γ) =
        cI ^ K * (((X : ℝ) ^ (2 * α + 1 / 2) * (X : ℝ) ^ γ) / (W : ℝ)) := by ring
    rw [hre1, hre2, hXX] at hm
    exact hsum_err.trans hm
  have hlog3X_gt1 : 1 < Real.log (3 * (X : ℝ)) := by
    have h1 : Real.exp 1 < 3 * (X : ℝ) := by linarith only [Real.exp_one_lt_d9, hX1000R]
    exact (Real.lt_log_iff_exp_lt (by positivity)).mpr h1
  have hM1_pos : 0 < M1 := lt_of_lt_of_le (by positivity) hM1ge
  have hlt_M1 : M1 < Real.log (3 * (X : ℝ)) * M1 := by nlinarith only [hlog3X_gt1, hM1_pos]
  linarith only [htot, hM1ge, hlt_M1]

set_option maxHeartbeats 800000 in
private theorem maynard_cluster_core
    (hgrh_ex : ∃ C_grh : ℝ, 0 < C_grh ∧
      ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
        |(Finset.sum ((Finset.range (X + 1)).filter (fun k => k % q = a % q))
          (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
          C_grh * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    (hpsi : ∀ x : ℝ, (73.2 : ℝ) ≤ x →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n) - x| ≤
        Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi)) :
    ∃ C_cl : ℝ, 0 < C_cl ∧
      ∀ (m N₀ : ℕ), 1 ≤ m →
        ∃ y : ℕ, N₀ ≤ y ∧
          m + 1 ≤
            (((Finset.Icc y
                (y + ⌊C_cl * ((m : ℝ) ^ 3) * Real.exp (4 * (m : ℝ))⌋₊)).filter
              (fun p : ℕ => p.Prime)).card) := by
  obtain ⟨C_grh, hC_grh, hgrh⟩ := hgrh_ex
  obtain ⟨C0, hC0, hsqf1, hdiv_tot⟩ := exists_sqf_div_totient_bound
  refine ⟨maynardCcl, by unfold maynardCcl; positivity, fun m N₀ hm => ?_⟩
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  set A : ℝ := maynardA m
  set K : ℕ := maynardK m
  have hA24 : (24 : ℝ) ≤ A := maynardA_ge_24 hm
  have hApos : 0 < A := by linarith
  have hK12 : 10 ^ 12 ≤ K := maynardK_ge_10pow12 hm
  have hKpos : 0 < K := by omega
  have hKR_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
  obtain ⟨h, hinj, hadm, hh_props⟩ := exists_admissible_primes_gt hpsi hK12
  set H_max : ℕ := 20 * K * (Nat.ceil (Real.log (K : ℝ)) + 1)
  have hH_le_diam : H_max ≤ ⌊maynardCcl * ((m : ℝ) ^ 3) * Real.exp (4 * (m : ℝ))⌋₊ := diameter_le_Ccl hm
  have hh_le_H : ∀ i : Fin K, h i ≤ H_max := fun i => (hh_props i).2.2
  set ε : ℝ := 1 / (40 * A)
  have hε0 : 0 < ε := by dsimp only [ε]; positivity
  have hε1 : ε ≤ 1 / 4 := by dsimp only [ε]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hε960 : ε ≤ 1 / 960 := by dsimp only [ε]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  set D : ℕ := max H_max (max (Nat.ceil (64 / ε) * 2 ^ (4 * K * K)) (Nat.ceil (256 / ε ^ 2) * (K * K + 1)))
  have hD_H : ∀ i : Fin K, h i ≤ D := fun i => (hh_le_H i).trans (le_max_left _ _)
  have hD64 : Nat.ceil (64 / ε) * 2 ^ (4 * K * K) ≤ D := le_trans (le_max_left _ _) (le_max_right _ _)
  have hD4_Q1 : Nat.ceil (4 / ε) * 2 ^ (4 * K * K) ≤ D := by
    have hc : Nat.ceil (4 / ε) ≤ Nat.ceil (64 / ε) :=
      Nat.ceil_mono (div_le_div_of_nonneg_right (by norm_num) hε0.le)
    exact (Nat.mul_le_mul_right _ hc).trans hD64
  have hD_eps2 : Nat.ceil (256 / ε ^ 2) * (K * K + 1) ≤ D := le_trans (le_max_right _ _) (le_max_right _ _)
  have hD4 : 4 ≤ D := by
    have h1 : (256 : ℝ) ≤ 64 / ε := by rw [le_div_iff₀ hε0]; linarith
    have h2 : 256 ≤ Nat.ceil (64 / ε) := by exact_mod_cast (h1.trans (Nat.le_ceil _))
    have h3 : 1 ≤ 2 ^ (4 * K * K) := Nat.one_le_two_pow
    have h4 : 256 * 1 ≤ Nat.ceil (64 / ε) * 2 ^ (4 * K * K) := Nat.mul_le_mul h2 h3
    omega
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hD_sqf : ((K * K : ℕ) : ℝ) * (2 / (D : ℝ)) ≤ ε / 8 := by
    have hDR : (256 / ε ^ 2) * ((K * K : ℕ) : ℝ) ≤ (D : ℝ) := by
      have h1 : ((Nat.ceil (256 / ε ^ 2) : ℕ) : ℝ) * (((K * K + 1 : ℕ) : ℝ)) ≤ (D : ℝ) := by exact_mod_cast hD_eps2
      have h2 : ((K * K : ℕ) : ℝ) ≤ ((K * K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (K * K)
      exact (mul_le_mul (Nat.le_ceil _) h2 (Nat.cast_nonneg _) (by positivity)).trans h1
    rw [mul_div_assoc', div_le_div_iff₀ hD_pos (by norm_num)]
    have hm1 := mul_le_mul_of_nonneg_left hDR (sq_nonneg ε)
    have hcan : ε ^ 2 * ((256 / ε ^ 2) * ((K * K : ℕ) : ℝ)) = 256 * ((K * K : ℕ) : ℝ) := by
      field_simp [hε0.ne']
    rw [hcan] at hm1
    have hle : ε * (256 * ((K * K : ℕ) : ℝ)) ≤ ε * (ε ^ 2 * (D : ℝ)) := by nlinarith
    have h16 : 16 * ((K * K : ℕ) : ℝ) ≤ ε * (D : ℝ) := by
      have : 16 * ((K * K : ℕ) : ℝ) * ε ≤ ε * (ε * (D : ℝ)) := by nlinarith
      nlinarith
    linarith
  have hD_pf : (K : ℝ) * (2 / (D : ℝ)) ≤ (ε / 8) * (ε / 8) := by
    have hDR : (256 / ε ^ 2) * (K : ℝ) ≤ (D : ℝ) := by
      have h1 : ((Nat.ceil (256 / ε ^ 2) : ℕ) : ℝ) * (((K * K + 1 : ℕ) : ℝ)) ≤ (D : ℝ) := by exact_mod_cast hD_eps2
      have h2 : (K : ℝ) ≤ ((K * K + 1 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.le_mul_self K).trans (Nat.le_succ _)
      exact (mul_le_mul (Nat.le_ceil _) h2 (Nat.cast_nonneg _) (by positivity)).trans h1
    have hcan : ε ^ 2 * ((256 / ε ^ 2) * (K : ℝ)) = 256 * (K : ℝ) := by field_simp [hε0.ne']
    have hm1 := mul_le_mul_of_nonneg_left hDR (sq_nonneg ε)
    rw [hcan] at hm1
    rw [mul_div_assoc', show (ε / 8) * (ε / 8) = ε ^ 2 / 64 by ring, div_le_div_iff₀ hD_pos (by norm_num)]
    linarith
  set W : ℕ := TZPS.primorial D
  have hW_pos : 1 ≤ W := TZPS.primorial_pos D
  have hW_posR : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW_pos
  have hphiW_posR : (0 : ℝ) < (W.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hW_pos
  set cW : ℝ := (W.totient : ℝ) / (W : ℝ)
  have hcW_pos : 0 < cW := div_pos hphiW_posR hW_posR
  obtain ⟨v0, _, hv0_cop⟩ := exists_good_v0 hadm D
  set B : ℝ := A * (K : ℝ)
  have hBpos : 0 < B := mul_pos hApos hKR_pos
  set τ : ℝ := (Real.exp A - 1) / B
  have hexpA_gt : (10 : ℝ) ^ 10 < Real.exp A := lt_of_lt_of_le exp_24_gt (Real.exp_le_exp.mpr hA24)
  have hBτ_eq : B * τ = Real.exp A - 1 := mul_div_cancel₀ _ hBpos.ne'
  have h1Bτ_eq : 1 + B * τ = Real.exp A := by linarith
  have hlog1Bτ : Real.log (1 + B * τ) = A := by rw [h1Bτ_eq, Real.log_exp]
  have hBτ_ge1 : 1 ≤ B * τ := by linarith
  have hτ0 : 0 < τ := div_pos (by linarith) hBpos
  have hτ_le_A3 : τ ≤ 1 / (100 * A ^ 3) := by
    have hK_ge : 100 * A ^ 2 * Real.exp A ≤ (K : ℝ) := Nat.le_ceil _
    have hB_ge : 100 * A ^ 3 * Real.exp A ≤ B := by
      have hm := mul_le_mul_of_nonneg_left hK_ge hApos.le
      dsimp only [B]; linarith
    dsimp only [τ]
    rw [div_le_div_iff₀ hBpos (by positivity)]
    have h1 : (Real.exp A - 1) * (100 * A ^ 3) ≤ 100 * A ^ 3 * Real.exp A := by nlinarith
    linarith
  have hτ1 : τ ≤ 1 := by
    have hA3 : (1 : ℝ) ≤ A ^ 3 := one_le_pow₀ (by linarith)
    have : 1 / (100 * A ^ 3) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    exact hτ_le_A3.trans this
  obtain ⟨R0, hR0_100, hR0_bds⟩ := exists_R0_sharp_wt_bounds hW_pos hBpos hτ0 hτ1 hBτ_ge1 hε0 hε1
  -- Set sieve exponent α = 1/4 - 1/(100*m) and choose X sufficiently large
  set α : ℝ := 1 / 4 - 1 / (100 * (m : ℝ))
  have hα_lo : (1 / 5 : ℝ) ≤ α := by
    have : 1 / (100 * (m : ℝ)) ≤ 1 / 100 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    dsimp only [α]; linarith
  have hα_pos : 0 < α := by linarith
  have hα_lt1 : α < 1 := by dsimp only [α]; linarith [show (0 : ℝ) < 1 / (100 * (m : ℝ)) by positivity]
  set γ : ℝ := 1 / (50 * (m : ℝ))
  have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
  have h2α_add : 2 * α + 1 / 2 + γ = 1 := by dsimp only [α, γ]; ring
  set cI : ℝ := (1 - ε) * cW * (1 / 2) / B
  have hcI_pos : 0 < cI := by
    have h1me : 0 < 1 - ε := by linarith
    dsimp only [cI]; positivity
  set Pbase : ℝ := 1 + C0 + Real.log (6 * (W : ℝ))
  have h6W_nn : 0 ≤ Real.log (6 * (W : ℝ)) := Real.log_nonneg (by linarith [show (1 : ℝ) ≤ (W : ℝ) by exact_mod_cast hW_pos])
  have hPbase_ge1 : 1 ≤ Pbase := by dsimp only [Pbase]; linarith
  set M_err : ℝ := (32 * (K : ℝ) * (1 + 2 * C_grh + 4) + 12 * (m : ℝ)) * (W : ℝ) * Pbase ^ (6 * K + 3) / cI ^ K
  obtain ⟨X_asymp, _, hX_asymp⟩ := exists_X_poly_log_le' M_err γ hγ_pos (6 * K + 3)
  obtain ⟨X_thr, hX_thr⟩ := exists_nat_gt
    (max ((max (R0 : ℝ) 100) ^ (1 / α)) (Real.exp (200 * (m : ℝ))))
  set X : ℕ := max (max N₀ (max (H_max + 10) X_asymp)) (max X_thr 1000)
  have hX_N0 : N₀ ≤ X := le_trans (le_max_left _ _) (le_max_left _ _)
  have hX_H : H_max + 10 ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hX_asymp_le : X_asymp ≤ X := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hX_thr_le : X_thr ≤ X := le_trans (le_max_left _ _) (le_max_right _ _)
  have hX1000 : 1000 ≤ X := le_trans (le_max_right _ _) (le_max_right _ _)
  have hX3 : 3 ≤ X := by omega
  have hX_posR : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hX1R : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hhX : ∀ i : Fin K, h i ≤ X := fun i => (hh_le_H i).trans (by omega)
  set R : ℕ := Nat.floor ((X : ℝ) ^ α)
  have hXα_gt : max (R0 : ℝ) 100 < (X : ℝ) ^ α := by
    have h1 : (max (R0 : ℝ) 100) ^ (1 / α) < (X : ℝ) :=
      lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hX_thr (by exact_mod_cast hX_thr_le))
    have h2 := Real.rpow_lt_rpow (by positivity) h1 hα_pos
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα_pos.ne', Real.rpow_one] at h2
    exact h2
  have hR_ge_R0 : R0 ≤ R := Nat.le_floor ((le_max_left _ _).trans hXα_gt.le)
  have hR100 : 100 ≤ R := Nat.le_floor ((le_max_right _ _).trans hXα_gt.le)
  have hR2 : 2 ≤ R := by omega
  have hR_le_Xα : (R : ℝ) ≤ (X : ℝ) ^ α := Nat.floor_le (by positivity)
  have hRX : R < X := by
    have h1 : (X : ℝ) ^ α < (X : ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (show 1 < X by omega)) hα_lt1
    exact_mod_cast (lt_of_le_of_lt hR_le_Xα h1)
  have hlogX_big : 200 * (m : ℝ) ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp (200 * (m : ℝ)) < (X : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hX_thr (by exact_mod_cast hX_thr_le))
    exact ((Real.lt_log_iff_exp_lt hX_posR).mpr h1).le
  have hlogX_ge1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by linarith
  set L : ℝ := Real.log (R : ℝ)
  have hL_ge1 : 1 ≤ L := by
    have h1 : Real.exp 1 ≤ (R : ℝ) := by
      have : (100 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR100
      linarith [Real.exp_one_lt_d9]
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  have hL_pos : 0 < L := by linarith
  have hL_le_logX : L ≤ Real.log (X : ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0 < R by omega)) (by exact_mod_cast hRX.le)
  have hlog3X_pos : 0 < Real.log (3 * (X : ℝ)) := Real.log_pos (by linarith)
  have hL_ratio : (1 / 4 - 1 / (50 * (m : ℝ))) * Real.log (3 * (X : ℝ)) ≤ L := by
    have hR_half : (X : ℝ) ^ α / 2 ≤ (R : ℝ) := by
      have h1 : (X : ℝ) ^ α - 1 < (R : ℝ) := Nat.sub_one_lt_floor _
      have h2 : (100 : ℝ) < (X : ℝ) ^ α := lt_of_le_of_lt (le_max_right _ _) hXα_gt
      linarith
    have hL_lo := Real.log_le_log (by positivity) hR_half
    rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hX_posR] at hL_lo
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlog3 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hlog3X : Real.log (3 * (X : ℝ)) = Real.log 3 + Real.log (X : ℝ) :=
      Real.log_mul (by norm_num) hX_posR.ne'
    have hdiff : (1 / (100 * (m : ℝ))) * Real.log (X : ℝ) ≥ 2 := by
      have := mul_le_mul_of_nonneg_left hlogX_big (by positivity : 0 ≤ 1 / (100 * (m : ℝ)))
      have heq : 1 / (100 * (m : ℝ)) * (200 * (m : ℝ)) = 2 := by field_simp [show (m : ℝ) ≠ 0 by linarith]; ring
      linarith
    rw [hlog3X]
    have h1 : (1 / 4 - 1 / (50 * (m : ℝ))) * (Real.log 3 + Real.log (X : ℝ)) ≤
        (1 / 4 - 1 / (50 * (m : ℝ))) * Real.log (X : ℝ) + 1 / 2 := by
      have hle14 : 1 / 4 - 1 / (50 * (m : ℝ)) ≤ 1 / 4 := by linarith [show (0 : ℝ) < 1 / (50 * (m : ℝ)) by positivity]
      have hnn3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      nlinarith
    have h2 : (1 / 4 - 1 / (50 * (m : ℝ))) * Real.log (X : ℝ) =
        α * Real.log (X : ℝ) - (1 / (100 * (m : ℝ))) * Real.log (X : ℝ) := by dsimp only [α]; ring
    linarith
  -- Apply SharpWeight1D bounds at R
  obtain ⟨hI_lo, hI_hi, hJ_lo, hJ_hi, hV_hi⟩ := hR0_bds R hR_ge_R0
  rw [h1Bτ_eq] at hI_lo hI_hi hJ_lo hJ_hi
  rw [Real.log_exp] at hJ_lo hJ_hi
  have hexp_neg : 1 / Real.exp A ≤ ε / 2 := by
    have h1 := exp_neg_le_inv_100A hA24
    rw [Real.exp_neg, ← one_div] at h1
    have h2 : 1 / (100 * A) ≤ ε / 2 := by dsimp only [ε]; rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    exact h1.trans h2
  have h1mexp_ge : 1 / 2 ≤ 1 - 1 / Real.exp A := by linarith
  have hI_ge_cI : cI ≤ mI1 W B τ R := by
    have h1 : cI ≤ (1 - ε) * cW * L * (1 - 1 / Real.exp A) / B := by
      dsimp only [cI]
      refine div_le_div_of_nonneg_right ?_ hBpos.le
      have hmul : (1 / 2 : ℝ) ≤ L * (1 - 1 / Real.exp A) := by nlinarith only [hL_ge1, h1mexp_ge]
      have hm2 := mul_le_mul_of_nonneg_left hmul (mul_nonneg (show 0 ≤ 1 - ε by linarith only [hε1]) hcW_pos.le)
      linarith only [hm2]
    exact h1.trans hI_lo
  have hI_pos : 0 < mI1 W B τ R := lt_of_lt_of_le hcI_pos hI_ge_cI
  -- Verify Chebyshev hypotheses for SimplexConcentration
  have hJI_ratio : mJ1 W B τ R / mI1 W B τ R ≤ A + 1 / 10 := by
    rw [div_le_iff₀ hI_pos]
    have hcoef : (1 + ε) ≤ (1 - ε) * (1 - ε / 2) * (1 + 4 * ε) := by
      nlinarith only [hε0, hε960, sq_nonneg ε]
    have h1 : (1 + ε) * A ≤ (A + 1 / 10) * ((1 - ε) * (1 - 1 / Real.exp A)) := by
      have hA4 : (1 + 4 * ε) * A = A + 1 / 10 := by dsimp only [ε]; field_simp [hApos.ne']; ring
      have h2 : (1 - ε) * (1 - ε / 2) ≤ (1 - ε) * (1 - 1 / Real.exp A) :=
        mul_le_mul_of_nonneg_left (by linarith only [hexp_neg]) (by linarith only [hε1])
      have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 1 + 4 * ε by positivity)
      have h4 := mul_le_mul_of_nonneg_right (hcoef.trans h3) hApos.le
      have h4' : (1 - ε) * (1 - 1 / Real.exp A) * (1 + 4 * ε) * A =
          (A + 1 / 10) * ((1 - ε) * (1 - 1 / Real.exp A)) := by
        rw [mul_assoc, hA4, mul_comm]
      exact h4.trans_eq h4'
    have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg (mul_nonneg hcW_pos.le hL_pos.le) hBpos.le)
    have h3 := mul_le_mul_of_nonneg_left hI_lo (show 0 ≤ A + 1 / 10 by linarith only [hA24])
    have hre1 : cW * L / B * ((1 + ε) * A) = (1 + ε) * cW * L * A / B := by ring
    have hre2 : cW * L / B * ((A + 1 / 10) * ((1 - ε) * (1 - 1 / Real.exp A))) =
        (A + 1 / 10) * ((1 - ε) * cW * L * (1 - 1 / Real.exp A) / B) := by ring
    linarith only [hJ_hi, h2, h3, hre1, hre2]
  have hgap_ge : 4 / (5 * A) ≤ 1 - τ - ((K - 1 : ℕ) : ℝ) * (mM1 W B τ R / mI1 W B τ R) := by
    have hM_eq := mM1_eq (W := W) (τ := τ) hBpos hR2
    have hK1_le : ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.sub_le K 1
    have hM_nn : 0 ≤ mM1 W B τ R / mI1 W B τ R := by
      refine div_nonneg ?_ hI_pos.le
      unfold mM1; refine Finset.sum_nonneg fun d hd => ?_
      have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (mem_Icc.mp hd).1)
      positivity
    have hKm : ((K - 1 : ℕ) : ℝ) * (mM1 W B τ R / mI1 W B τ R) ≤ 1 - 9 / (10 * A) := by
      have h1 : ((K - 1 : ℕ) : ℝ) * (mM1 W B τ R / mI1 W B τ R) ≤ (K : ℝ) * (mM1 W B τ R / mI1 W B τ R) :=
        mul_le_mul_of_nonneg_right hK1_le hM_nn
      have h2 : (K : ℝ) * (mM1 W B τ R / mI1 W B τ R) = (mJ1 W B τ R / mI1 W B τ R - 1) / A := by
        rw [hM_eq]
        have hstep1 : (mJ1 W B τ R - mI1 W B τ R) / B / mI1 W B τ R = (mJ1 W B τ R / mI1 W B τ R - 1) / B := by
          field_simp [hBpos.ne', hI_pos.ne']
        rw [hstep1]
        have hdiv : ∀ x : ℝ, (K : ℝ) * (x / B) = x / A := fun x => by
          dsimp only [B]; field_simp [hApos.ne', hKR_pos.ne']
        exact hdiv _
      have h3 : (mJ1 W B τ R / mI1 W B τ R - 1) / A ≤ (A - 9 / 10) / A :=
        div_le_div_of_nonneg_right (by linarith only [hJI_ratio]) hApos.le
      have h4 : (A - 9 / 10) / A = 1 - 9 / (10 * A) := by field_simp [hApos.ne']
      linarith only [h1, h2, h3, h4]
    have hτ_small : τ ≤ 1 / (10 * A) := by
      have hA2 : 1 ≤ A ^ 2 := by nlinarith only [hA24]
      have h10A : 10 * A ≤ 100 * A ^ 3 := by
        have : 10 * A * 1 ≤ 100 * A * A ^ 2 := mul_le_mul (by linarith only [hA24]) hA2 (by norm_num) (by positivity)
        linarith only [this, show 100 * A * A ^ 2 = 100 * A ^ 3 by ring]
      have h1 : 1 / (100 * A ^ 3) ≤ 1 / (10 * A) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) h10A
      exact hτ_le_A3.trans h1
    have hdiff : 1 - 1 / (10 * A) - (1 - 9 / (10 * A)) = 4 / (5 * A) := by field_simp [hApos.ne']; ring
    linarith only [hKm, hτ_small, hdiff]
  have hgap_pos : 0 < 1 - τ - ((K - 1 : ℕ) : ℝ) * (mM1 W B τ R / mI1 W B τ R) :=
    lt_of_lt_of_le (by positivity) hgap_ge
  have hcheb : ((K - 1 : ℕ) : ℝ) * (mV1 W B τ R / mI1 W B τ R) ≤
      (ε / 8) * (1 - τ - ((K - 1 : ℕ) : ℝ) * (mM1 W B τ R / mI1 W B τ R)) ^ 2 := by
    have hV_nn : 0 ≤ mV1 W B τ R := Finset.sum_nonneg fun _ _ => div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Nat.cast_nonneg _)
    have hK1_le : ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.sub_le K 1
    have hVI : mV1 W B τ R / mI1 W B τ R ≤ 3 * τ / B := by
      rw [div_le_iff₀ hI_pos]
      have h1 : 1 + ε ≤ 3 * ((1 - ε) * (1 - 1 / Real.exp A)) := by nlinarith only [hε960, h1mexp_ge]
      have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg (mul_nonneg (mul_nonneg hcW_pos.le hL_pos.le) hτ0.le) (sq_nonneg B))
      have h3 := mul_le_mul_of_nonneg_left hI_lo (show 0 ≤ 3 * τ / B by positivity)
      have hre1 : cW * L * τ / B ^ 2 * (1 + ε) = (1 + ε) * cW * L * τ / B ^ 2 := by ring
      have hre2 : cW * L * τ / B ^ 2 * (3 * ((1 - ε) * (1 - 1 / Real.exp A))) =
          3 * τ / B * ((1 - ε) * cW * L * (1 - 1 / Real.exp A) / B) := by ring
      linarith only [hV_hi, h2, h3, hre1, hre2]
    have hlhs : ((K - 1 : ℕ) : ℝ) * (mV1 W B τ R / mI1 W B τ R) ≤ 3 / (100 * A ^ 4) := by
      have h1 : ((K - 1 : ℕ) : ℝ) * (mV1 W B τ R / mI1 W B τ R) ≤ (K : ℝ) * (3 * τ / B) :=
        mul_le_mul hK1_le hVI (div_nonneg hV_nn hI_pos.le) hKR_pos.le
      have h2 : (K : ℝ) * (3 * τ / B) = 3 * τ / A := by dsimp only [B]; field_simp [hApos.ne', hKR_pos.ne']
      have h3 : 3 * τ / A ≤ 3 * (1 / (100 * A ^ 3)) / A :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hτ_le_A3 (by norm_num)) hApos.le
      have h4 : 3 * (1 / (100 * A ^ 3)) / A = 3 / (100 * A ^ 4) := by field_simp [hApos.ne']
      linarith only [h1, h2, h3, h4]
    have hrhs : 1 / (500 * A ^ 3) ≤ (ε / 8) * (1 - τ - ((K - 1 : ℕ) : ℝ) * (mM1 W B τ R / mI1 W B τ R)) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hgap_ge 2
      have hm := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ ε / 8)
      have heq : (ε / 8) * (4 / (5 * A)) ^ 2 = 1 / (500 * A ^ 3) := by
        dsimp only [ε]; field_simp [hApos.ne']; ring
      linarith
    have hmid : 3 / (100 * A ^ 4) ≤ 1 / (500 * A ^ 3) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hA15 : 15 ≤ A := by linarith
      have : 15 * (100 * A ^ 3) ≤ A * (100 * A ^ 3) := mul_le_mul_of_nonneg_right hA15 (by positivity)
      linarith [show 3 * (500 * A ^ 3) = 15 * (100 * A ^ 3) by ring, show 1 * (100 * A ^ 4) = A * (100 * A ^ 3) by ring]
    exact hlhs.trans (hmid.trans hrhs)
  -- Setup sieve weight y, lam, and apply S1_sum_approx + Q1_upper_eps + S2_lower_bound_eps
  set y := yMaynard W B τ R
  set lam := lambdaOfY K R W y
  have hy_supp : ∀ r, r ∉ TupleBox K R W → y r = 0 := fun _ hr => yMaynard_supp hr
  have hy_nn : ∀ r, 0 ≤ y r := fun r => yMaynard_nonneg hBpos.le hR2 r
  have hy_dec : ∀ r c : Fin K → ℕ, (∀ i, 1 ≤ c i) → y (fun i => r i * c i) ≤ y r :=
    fun r c hc => yMaynard_dec hBpos.le hR2 r c hc
  have hy_abs1 : ∀ r, |y r| ≤ 1 := fun r => yMaynard_abs_le_one hBpos.le hR2 r
  set B_lam : ℝ := (Real.log (R : ℝ) + C0) ^ (2 * K)
  have hBlam_nn : 0 ≤ B_lam := by dsimp only [B_lam]; positivity
  have hBlam : ∀ d ∈ TupleBox K R W, |lam d| ≤ B_lam := fun d _ =>
    abs_lambdaOfY_le (by omega) y hC0 hsqf1 hdiv_tot hy_abs1 d
  set T : Finset ℕ := (Finset.Icc X (2 * X)).filter (fun n => n % W = v0 % W)
  let wn : ℕ → ℝ := fun n =>
    (∑ d ∈ SqfTupleBox K R W, if ∀ i : Fin K, d i ∣ n + h i then lam d else 0) ^ 2
  set S1_val : ℝ := ∑ n ∈ T, wn n
  set E1 : ℝ := 3 * ((TupleBox K R W).card : ℝ) ^ 2 * B_lam ^ 2
  set E2 : ℝ := ((TupleBox K R W).card : ℝ) ^ 2 * B_lam ^ 2 *
    (1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W : ℝ) * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2 +
      4 * Real.sqrt (3 * (X : ℝ)) * (Real.log (3 * (X : ℝ))) ^ 2)
  have hS1_hi : S1_val ≤ (1 + ε) * ((X : ℝ) / (W : ℝ)) * (mI1 W B τ R) ^ K + E1 := by
    have hS1 := S1_sum_approx (X := X) (v0 := v0) hinj hD_H (by omega) lam (TupleBox K R W)
      (Finset.filter_subset _ _) (fun d _ hnd => lambdaOfY_eq_zero_of_not_TupleBox y hy_supp hnd) hBlam_nn hBlam
    have hQ1 := Q1_upper_eps (by omega) hε0 hε1 hD4_Q1 y
      (fun r hr => hy_supp r (fun htb => hr (mem_filter.mp htb).1)) hy_nn hy_dec
    have hDsq := D_sqf_yMaynard_le (K := K) (W := W) (B := B) (τ := τ) hBpos.le hR2
    rw [abs_le] at hS1
    have hQ1_hi : Q1 K R W lam ≤ (1 + ε) * (mI1 W B τ R) ^ K :=
      hQ1.trans (mul_le_mul_of_nonneg_left hDsq (by linarith))
    have hm := mul_le_mul_of_nonneg_left hQ1_hi (by positivity : 0 ≤ (X : ℝ) / (W : ℝ))
    linarith [hS1.2, hm]
  have hS2_sum_lo : (K : ℝ) * ((1 - ε) * (1 - ε) * ((X : ℝ) / (W.totient : ℝ)) *
        (mJ1 W B τ R) ^ 2 * (mI1 W B τ R) ^ (K - 1)) - (K : ℝ) * E2 ≤
      Real.log (3 * (X : ℝ)) * ∑ j : Fin K, ∑ n ∈ T.filter (fun n => (n + h j).Prime), wn n := by
    rw [Finset.mul_sum]
    have hper : ∀ j : Fin K,
        (1 - ε) * (1 - ε) * ((X : ℝ) / (W.totient : ℝ)) * (mJ1 W B τ R) ^ 2 * (mI1 W B τ R) ^ (K - 1) - E2 ≤
        Real.log (3 * (X : ℝ)) * ∑ n ∈ T.filter (fun n => (n + h j).Prime), wn n := by
      intro j
      have hS2 := S2_lower_bound_eps hinj hD_H (by omega) hRX hX3 hhX hε0 hε1 hD64 j (hv0_cop j)
        hC_grh hgrh y hy_supp hy_nn hy_dec hBlam_nn hBlam
      have hD2 := D2_diag_yMaynard_lower hBpos.le hτ0.le hτ1 hR2 hD4 hε0 hε1 hD_sqf hD_pf hI_pos hgap_pos hcheb j
      have hm := mul_le_mul_of_nonneg_left hD2
        (mul_nonneg (show 0 ≤ 1 - ε by linarith only [hε1]) (div_nonneg hX_posR.le hphiW_posR.le))
      have hre : (1 - ε) * ((X : ℝ) / (W.totient : ℝ)) * ((1 - ε) * mJ1 W B τ R ^ 2 * mI1 W B τ R ^ (K - 1)) =
          (1 - ε) * (1 - ε) * ((X : ℝ) / (W.totient : ℝ)) * mJ1 W B τ R ^ 2 * mI1 W B τ R ^ (K - 1) := by ring
      linarith
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hper j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    linarith
  -- Main term comparison: M2 >= (m + 1) * log(3*X) * M1
  set M1 : ℝ := (1 + ε) * ((X : ℝ) / (W : ℝ)) * (mI1 W B τ R) ^ K
  set M2 : ℝ := (K : ℝ) * ((1 - ε) * (1 - ε) * ((X : ℝ) / (W.totient : ℝ)) *
      (mJ1 W B τ R) ^ 2 * (mI1 W B τ R) ^ (K - 1))
  have hM1_ge : cI ^ K * ((X : ℝ) / (W : ℝ)) ≤ M1 := by
    have hpow := pow_le_pow_left₀ hcI_pos.le hI_ge_cI K
    have h1 : 1 * ((X : ℝ) / (W : ℝ)) * cI ^ K ≤ (1 + ε) * ((X : ℝ) / (W : ℝ)) * (mI1 W B τ R) ^ K :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hpow (by positivity) (by positivity)
    linarith
  have hM2_ge_M1 : ((m : ℝ) + 1) * Real.log (3 * (X : ℝ)) * M1 ≤ M2 :=
    main_term_ratio_bound m K hm (by omega) A B L (W : ℝ) (W.totient : ℝ) (X : ℝ) ε
      (mI1 W B τ R) (mJ1 W B τ R) rfl rfl rfl hW_posR hphiW_posR hX_posR hL_pos hI_pos
      hlog3X_pos hL_ratio hI_hi hJ_lo
  -- Error absorption: K * E2 + m * log(3*X) * E1 < log(3*X) * M1
  have herr_lt : (K : ℝ) * E2 + (m : ℝ) * Real.log (3 * (X : ℝ)) * E1 < Real.log (3 * (X : ℝ)) * M1 :=
    error_absorption_core m K W R X C_grh C0 α γ cI M1 ((TupleBox K R W).card : ℝ)
      hKpos hW_pos (by omega) hRX hX1000 hC_grh hC0 h2α_add hcI_pos hR_le_Xα
      (Nat.cast_nonneg _) (card_TupleBox_le (K := K) (W := W) (show 1 ≤ R by omega))
      hM1_ge (hX_asymp X hX_asymp_le)
  -- Strict sieve inequality -> pigeonhole -> prime cluster in [y, y + H_max]
  have hstrict : (m : ℝ) * S1_val < ∑ j : Fin K, ∑ n ∈ T.filter (fun n => (n + h j).Prime), wn n := by
    have hmul_S1 : Real.log (3 * (X : ℝ)) * ((m : ℝ) * S1_val) ≤
        (m : ℝ) * Real.log (3 * (X : ℝ)) * M1 + (m : ℝ) * Real.log (3 * (X : ℝ)) * E1 := by
      have hm := mul_le_mul_of_nonneg_left hS1_hi (mul_nonneg (Nat.cast_nonneg m) hlog3X_pos.le)
      linarith
    have hlt_log : Real.log (3 * (X : ℝ)) * ((m : ℝ) * S1_val) <
        Real.log (3 * (X : ℝ)) * ∑ j : Fin K, ∑ n ∈ T.filter (fun n => (n + h j).Prime), wn n := by
      linarith
    exact lt_of_mul_lt_mul_left hlt_log hlog3X_pos.le
  obtain ⟨n, hnT, hcard⟩ := pigeonhole_primes T h wn (fun _ _ => sq_nonneg _) hstrict
  have hn_Icc := mem_Icc.mp (mem_filter.mp hnT).1
  refine ⟨n, hX_N0.trans hn_Icc.1, ?_⟩
  have hsub_img : (Finset.univ.filter (fun j : Fin K => (n + h j).Prime)).image (fun j => n + h j) ⊆
      (Finset.Icc n (n + ⌊maynardCcl * ((m : ℝ) ^ 3) * Real.exp (4 * (m : ℝ))⌋₊)).filter (fun p : ℕ => p.Prime) := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hp
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.le_add_right n (h j), ?_⟩, (mem_filter.mp hj).2⟩
    exact Nat.add_le_add_left ((hh_le_H j).trans hH_le_diam) n
  have hinj_shift : Function.Injective (fun j : Fin K => n + h j) :=
    fun _ _ heq => hinj (Nat.add_left_cancel heq)
  have hcard_img := Finset.card_image_of_injective (Finset.univ.filter (fun j : Fin K => (n + h j).Prime)) hinj_shift
  exact hcard.trans (hcard_img ▸ Finset.card_le_card hsub_img)

theorem maynard_cluster_of_grh_and_schoenfeld
    (hgrh_ex : ∃ C_grh : ℝ, 0 < C_grh ∧
      ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
        |(Finset.sum ((Finset.range (X + 1)).filter (fun k => k % q = a % q))
          (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
          C_grh * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    (hpsi : ∀ x : ℝ, (73.2 : ℝ) ≤ x →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n) - x| ≤
        Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi)) :
    (letI := Classical.propDecidable;
    ∃ C_cl : ℝ, 0 < C_cl ∧
      ∀ (m N₀ : ℕ), 1 ≤ m →
        ∃ y : ℕ, N₀ ≤ y ∧
          m + 1 ≤
            (((Finset.Icc y
                (y + ⌊C_cl * ((m : ℝ) ^ 3) * Real.exp (4 * (m : ℝ))⌋₊)).filter
              (fun p : ℕ => p.Prime)).card)) := by
  obtain ⟨C_cl, hC, hmain⟩ := maynard_cluster_core hgrh_ex hpsi
  refine ⟨C_cl, hC, fun m N₀ hm => ?_⟩
  obtain ⟨y, hy, hcard⟩ := hmain m N₀ hm
  refine ⟨y, hy, ?_⟩
  convert hcard using 2
  ext p; simp

end MaynardExpCluster
