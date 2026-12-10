import Mathlib
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.Analytic2

noncomputable section

namespace Conjectures.Cuts.Task526cAnalytic

open Real Complex Finset Filter Metric Set MeasureTheory ArithmeticFunction
open scoped BigOperators Topology Classical
open Conjectures.Goldbach.GmUnsmoothPsiApAux

private lemma tail_w_upper_optionD_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {U T : ℝ} (hU : 10000 ≤ U) (hUT : 7 / 5 * U ≤ T)
    (Z : Finset ℂ) (hZ : ∀ ρ, ρ ∈ Z ↔ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T ∧ χ.LFunction ρ = 0) :
    ∑ ρ ∈ Z.filter (fun ρ => 60 < |ρ.im|), (analyticOrderNatAt χ.LFunction ρ : ℝ) *
      (if |ρ.im| ≤ 7 / 5 * U then
        (1 - 0.332 * (|ρ.im| / U) ^ 2 + (2 / 45 : ℝ) * (|ρ.im| / U) ^ 4) / |ρ.im|
       else U ^ 2 / |ρ.im| ^ 3) ≤
      (1 / (2 * Real.pi)) * (Real.log U) ^ 2 + (1 / Real.pi) * Real.log (q : ℝ) * Real.log U -
        0.4865 * Real.log U - 1.1930 * Real.log (q : ℝ) - 0.0760 := by
  classical
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
  have hU0 : 0 < U := by linarith
  set aU : ℝ := 7 / 5 * U
  have h60aU : (60 : ℝ) ≤ aU := by dsimp [aU]; linarith
  have haU0 : 0 < aU := by dsimp [aU]; linarith
  have hT0 : 0 < T := by linarith
  set K0 : ℝ := Real.log (2 * Real.pi)
  set Q : ℝ := Real.log (q : ℝ)
  set L : ℝ := Real.log U
  set Aq : ℝ := (Q - K0) / Real.pi
  set B : ℝ := 1 / Real.pi
  let gL : ℝ → ℝ := fun t => 1 / t - (83 / 250 : ℝ) * t / U ^ 2 + (2 / 45 : ℝ) * t ^ 3 / U ^ 4
  let gR : ℝ → ℝ := fun t => U ^ 2 / t ^ 3
  let FL : ℝ → ℝ := fun t =>
    Aq * (Real.log t - (83 / 500 : ℝ) * t ^ 2 / U ^ 2 + (1 / 90 : ℝ) * t ^ 4 / U ^ 4) +
    B * ((Real.log t) ^ 2 / 2 - (83 / 500 : ℝ) * (t ^ 2 / U ^ 2) * (Real.log t - 1 / 2) +
         (1 / 90 : ℝ) * (t ^ 4 / U ^ 4) * (Real.log t - 1 / 4)) +
    0.35 * (-1 / t - (83 / 250 : ℝ) * t / U ^ 2 + (2 / 135 : ℝ) * t ^ 3 / U ^ 4)
  let FR : ℝ → ℝ := fun t =>
    U ^ 2 * (-Aq / (2 * t ^ 2) - B * (Real.log t + 1 / 2) / (2 * t ^ 2) - 0.35 / (3 * t ^ 3))
  have hst :
      ∑ ρ ∈ Z.filter (fun ρ => 60 < |ρ.im|), (analyticOrderNatAt χ.LFunction ρ : ℝ) *
        (if |ρ.im| ≤ aU then
          (1 - 0.332 * (|ρ.im| / U) ^ 2 + (2 / 45 : ℝ) * (|ρ.im| / U) ^ 4) / |ρ.im|
         else U ^ 2 / |ρ.im| ^ 3) ≤
      gL 60 * (0.7 * Real.log ((q : ℝ) * 60) + 13) + (FL aU - FL 60) +
      gR aU * (0.7 * Real.log ((q : ℝ) * aU) + 13) + (FR T - FR aU) :=
    tail_w_optionD_stieltjes_eval χ hχ hU hUT Z hZ
  have hQ_nn : 0 ≤ Q := Real.log_nonneg hq1
  have hL_nn : 0 ≤ L := Real.log_nonneg (by linarith)
  have hK0_bnds : (1.8377 : ℝ) ≤ K0 ∧ K0 ≤ 1.8380 := by
    obtain ⟨h1, h2⟩ := log_two_pi_e_bounds
    have heq : Real.log (2 * Real.pi * Real.exp 1) = K0 + 1 := by
      dsimp [K0]; rw [Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
    constructor <;> linarith
  have hlog60_bnds : (4.094337 : ℝ) ≤ Real.log 60 ∧ Real.log 60 ≤ 4.094352 := by
    have h := logLo_le_log_le_logHi (n := 60) (by norm_num)
    have hlo : 4094337 ≤ logLo 60 := by decide +kernel
    have hhi : logHi 60 ≤ 4094352 := by decide +kernel
    have h1 : (4094337 : ℝ) ≤ (logLo 60 : ℝ) := by exact_mod_cast hlo
    have h2 : (logHi 60 : ℝ) ≤ 4094352 := by exact_mod_cast hhi
    push_cast at h
    constructor <;> linarith
  have hlog75_bnds : (0.336463 : ℝ) ≤ Real.log (7 / 5) ∧ Real.log (7 / 5) ≤ 0.336479 := by
    have h7 := logLo_le_log_le_logHi (n := 7) (by norm_num)
    have h5 := logLo_le_log_le_logHi (n := 5) (by norm_num)
    have h7l : 1945906 ≤ logLo 7 := by decide +kernel
    have h7h : logHi 7 ≤ 1945915 := by decide +kernel
    have h5l : 1609436 ≤ logLo 5 := by decide +kernel
    have h5h : logHi 5 ≤ 1609443 := by decide +kernel
    have h7lr : (1945906 : ℝ) ≤ (logLo 7 : ℝ) := by exact_mod_cast h7l
    have h7hr : (logHi 7 : ℝ) ≤ 1945915 := by exact_mod_cast h7h
    have h5lr : (1609436 : ℝ) ≤ (logLo 5 : ℝ) := by exact_mod_cast h5l
    have h5hr : (logHi 5 : ℝ) ≤ 1609443 := by exact_mod_cast h5h
    rw [Real.log_div (by norm_num) (by norm_num)]
    push_cast at h7 h5
    constructor <;> linarith
  have hlog10000_hi : Real.log 10000 ≤ 9.2104 := by
    have h := (logLo_le_log_le_logHi (n := 10000) (by norm_num)).2
    have hhi : logHi 10000 ≤ 9210354 := by decide +kernel
    have hr : (logHi 10000 : ℝ) ≤ 9210354 := by exact_mod_cast hhi
    push_cast at h; linarith
  have hpi_lo : (3.1415 : ℝ) ≤ Real.pi := Real.pi_gt_d4.le
  have hpi_hi : Real.pi ≤ 3.1416 := Real.pi_lt_d4.le
  have hinv_pi_lo : 1 / (3.1416 : ℝ) ≤ 1 / Real.pi := one_div_le_one_div_of_le Real.pi_pos hpi_hi
  have hFR_T_np : FR T ≤ 0 := by
    dsimp [FR]
    have hlogT : Real.log 60 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
    have hpos : 0 ≤ Aq + B * (Real.log T + 1 / 2) := by
      have : Aq + B * (Real.log T + 1 / 2) = (Q + Real.log T - K0 + 1 / 2) / Real.pi := by dsimp [Aq, B]; ring
      rw [this]; exact div_nonneg (by linarith [hQ_nn, hlogT, hlog60_bnds.1, hK0_bnds.2]) Real.pi_pos.le
    have hneg : -Aq / (2 * T ^ 2) - B * (Real.log T + 1 / 2) / (2 * T ^ 2) - 0.35 / (3 * T ^ 3) ≤ 0 := by
      have : -Aq / (2 * T ^ 2) - B * (Real.log T + 1 / 2) / (2 * T ^ 2) =
          -(Aq + B * (Real.log T + 1 / 2)) / (2 * T ^ 2) := by ring
      rw [this]
      have h1 : -(Aq + B * (Real.log T + 1 / 2)) / (2 * T ^ 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      have h2 : 0 ≤ 0.35 / (3 * T ^ 3) := by positivity
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
  have hbd1 : gL 60 * (0.7 * Real.log ((q : ℝ) * 60) + 13) ≤ (1 / 60 : ℝ) * (0.7 * Q + 0.7 * Real.log 60 + 13) := by
    have hlogq60 : Real.log ((q : ℝ) * 60) = Q + Real.log 60 := Real.log_mul hq0.ne' (by norm_num)
    rw [hlogq60]
    have hgL60 : gL 60 ≤ 1 / 60 := by
      dsimp [gL]
      have h1 : (2 / 45 : ℝ) * (60 : ℝ) ^ 3 / U ^ 4 ≤ (83 / 250 : ℝ) * 60 / U ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hU2 : (10000 : ℝ) ^ 2 ≤ U ^ 2 := by nlinarith only [hU]
        have hU2p : (0 : ℝ) < U ^ 2 := pow_pos hU0 2
        nlinarith only [hU2, hU2p]
      linarith only [h1]
    have hpos : 0 ≤ 0.7 * (Q + Real.log 60) + 13 := by linarith only [hQ_nn, hlog60_bnds.1]
    have hmul := mul_le_mul_of_nonneg_right hgL60 hpos
    linarith only [hmul]
  have hbd2 : gR aU * (0.7 * Real.log ((q : ℝ) * aU) + 13) ≤ 0.00003 * Q + 0.0008 := by
    have hgRaU : gR aU = (125 / 343 : ℝ) / U := by dsimp [gR, aU]; field_simp [hU0.ne']; ring
    rw [hgRaU, Real.log_mul hq0.ne' haU0.ne']
    have hlogaU : Real.log aU ≤ aU / 10000 + 8.2104 := by
      have h1 : Real.log aU = Real.log (aU / 10000) + Real.log 10000 := by
        rw [Real.log_div haU0.ne' (by norm_num)]; ring
      have h2 : Real.log (aU / 10000) ≤ aU / 10000 - 1 := Real.log_le_sub_one_of_pos (by positivity)
      linarith only [h1, h2, hlog10000_hi]
    have hq_part : (125 / 343 : ℝ) / U * (0.7 * Q) ≤ 0.00003 * Q := by
      have h1 : (125 / 343 : ℝ) / U * 0.7 ≤ (125 / 343 : ℝ) / 10000 * 0.7 := by gcongr
      have h2 : (125 / 343 : ℝ) / U * 0.7 ≤ 0.00003 := by linarith only [h1]
      have h3 : (125 / 343 : ℝ) / U * (0.7 * Q) = ((125 / 343 : ℝ) / U * 0.7) * Q := by ring
      rw [h3]; exact mul_le_mul_of_nonneg_right h2 hQ_nn
    have hc_part : (125 / 343 : ℝ) / U * (0.7 * Real.log aU + 13) ≤ 0.0008 := by
      have h1 : 0.7 * Real.log aU + 13 ≤ 0.7 * (7 / 5 * U / 10000) + 18.74728 := by
        have haU_eq : aU = 7 / 5 * U := rfl
        linarith only [hlogaU, haU_eq]
      have h2 : (125 / 343 : ℝ) / U * (0.7 * Real.log aU + 13) ≤
          (125 / 343 : ℝ) / U * (0.7 * (7 / 5 * U / 10000) + 18.74728) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : (125 / 343 : ℝ) / U * (0.7 * (7 / 5 * U / 10000) + 18.74728) =
          (125 / 343 : ℝ) * (0.7 * 7 / 50000) + (125 / 343 : ℝ) * 18.74728 / U := by
        field_simp [hU0.ne']; ring
      have h4 : (125 / 343 : ℝ) * 18.74728 / U ≤ (125 / 343 : ℝ) * 18.74728 / 10000 := by gcongr
      linarith only [h2, h3, h4]
    have hsplit : (125 / 343 : ℝ) / U * (0.7 * (Q + Real.log aU) + 13) =
        (125 / 343 : ℝ) / U * (0.7 * Q) + (125 / 343 : ℝ) / U * (0.7 * Real.log aU + 13) := by ring
    linarith only [hsplit, hq_part, hc_part]
  have hFL60_lb : -FL 60 ≤ -Aq * Real.log 60 - B * ((Real.log 60) ^ 2 / 2) + 0.35 / 60 + 0.000003 * Q + 0.00001 := by
    have h60_pos1 : 0 ≤ Aq + B * (Real.log 60 - 1 / 2) := by
      have : Aq + B * (Real.log 60 - 1 / 2) = (Q + Real.log 60 - K0 - 1 / 2) / Real.pi := by dsimp [Aq, B]; ring
      rw [this]; exact div_nonneg (by linarith only [hQ_nn, hlog60_bnds.1, hK0_bnds.2]) Real.pi_pos.le
    have h60_pos2 : 0 ≤ Aq + B * (Real.log 60 - 1 / 4) := by
      have : Aq + B * (Real.log 60 - 1 / 4) = (Q + Real.log 60 - K0 - 1 / 4) / Real.pi := by dsimp [Aq, B]; ring
      rw [this]; exact div_nonneg (by linarith only [hQ_nn, hlog60_bnds.1, hK0_bnds.2]) Real.pi_pos.le
    have h1 : (83 / 500 : ℝ) * (60 : ℝ) ^ 2 / U ^ 2 * (Aq + B * (Real.log 60 - 1 / 2)) ≤ 0.000003 * Q + 0.000008 := by
      have hu2 : (83 / 500 : ℝ) * (60 : ℝ) ^ 2 / U ^ 2 ≤ (83 / 500 : ℝ) * (60 : ℝ) ^ 2 / 10000 ^ 2 := by gcongr
      have hu2' : (83 / 500 : ℝ) * (60 : ℝ) ^ 2 / U ^ 2 ≤ 0.000006 := by linarith only [hu2]
      have hab : Aq + B * (Real.log 60 - 1 / 2) ≤ (Q + 2) / 3 := by
        have : Aq + B * (Real.log 60 - 1 / 2) = (Q + Real.log 60 - K0 - 1 / 2) / Real.pi := by dsimp [Aq, B]; ring
        rw [this]
        calc (Q + Real.log 60 - K0 - 1 / 2) / Real.pi ≤ (Q + 2) / Real.pi :=
              div_le_div_of_nonneg_right (by linarith only [hlog60_bnds.2, hK0_bnds.1]) Real.pi_pos.le
          _ ≤ (Q + 2) / 3 := div_le_div_of_nonneg_left (by linarith only [hQ_nn]) (by norm_num) (by linarith only [hpi_lo])
      have hmul := mul_le_mul hu2' hab h60_pos1 (by norm_num)
      linarith only [hmul, hQ_nn]
    have h2 : 0 ≤ (1 / 90 : ℝ) * (60 : ℝ) ^ 4 / U ^ 4 * (Aq + B * (Real.log 60 - 1 / 4)) := by positivity
    have h3 : 0.35 * ((83 / 250 : ℝ) * 60 / U ^ 2) ≤ 0.000002 := by
      have h3' : (83 / 250 : ℝ) * 60 / U ^ 2 ≤ (83 / 250 : ℝ) * 60 / 10000 ^ 2 := by gcongr
      linarith only [h3']
    have h4 : 0 ≤ 0.35 * ((2 / 135 : ℝ) * (60 : ℝ) ^ 3 / U ^ 4) := by positivity
    have halg : -FL 60 = -Aq * Real.log 60 - B * ((Real.log 60) ^ 2 / 2) + 0.35 / 60 +
        (83 / 500 : ℝ) * (60 : ℝ) ^ 2 / U ^ 2 * (Aq + B * (Real.log 60 - 1 / 2)) -
        (1 / 90 : ℝ) * (60 : ℝ) ^ 4 / U ^ 4 * (Aq + B * (Real.log 60 - 1 / 4)) +
        0.35 * ((83 / 250 : ℝ) * 60 / U ^ 2) - 0.35 * ((2 / 135 : ℝ) * (60 : ℝ) ^ 3 / U ^ 4) := by
      dsimp [FL]; ring
    linarith only [halg, h1, h2, h3, h4]
  have hF_aU_ub : FL aU - FR aU ≤
      Aq * Real.log aU + B * ((Real.log aU) ^ 2 / 2) +
      (-151999 / 5512500 : ℝ) * (Aq + B * Real.log aU) + (770537 / 2756250 : ℝ) * B := by
    have hr1 : aU ^ 2 / U ^ 2 = (7 / 5 : ℝ) ^ 2 := by dsimp [aU]; field_simp [hU0.ne']
    have hr2 : aU ^ 4 / U ^ 4 = (7 / 5 : ℝ) ^ 4 := by dsimp [aU]; field_simp [hU0.ne']
    have hr3 : aU / U ^ 2 = (7 / 5 : ℝ) / U := by dsimp [aU]; field_simp [hU0.ne']
    have hr4 : aU ^ 3 / U ^ 4 = (7 / 5 : ℝ) ^ 3 / U := by dsimp [aU]; field_simp [hU0.ne']
    have hr5 : U ^ 2 / (2 * aU ^ 2) = 1 / (2 * (7 / 5 : ℝ) ^ 2) := by dsimp [aU]; field_simp [hU0.ne']
    have hr6 : U ^ 2 / (3 * aU ^ 3) = 1 / (3 * (7 / 5 : ℝ) ^ 3) / U := by dsimp [aU]; field_simp [hU0.ne']
    have hr7 : 1 / aU = (1 / (7 / 5 : ℝ)) / U := by dsimp [aU]; field_simp [hU0.ne']
    have hFL_simp : FL aU =
        Aq * (Real.log aU - (83 / 500 : ℝ) * (7 / 5) ^ 2 + (1 / 90 : ℝ) * (7 / 5) ^ 4) +
        B * ((Real.log aU) ^ 2 / 2 - (83 / 500 : ℝ) * (7 / 5) ^ 2 * (Real.log aU - 1 / 2) +
             (1 / 90 : ℝ) * (7 / 5) ^ 4 * (Real.log aU - 1 / 4)) +
        0.35 * (-(1 / (7 / 5 : ℝ)) / U - (83 / 250 : ℝ) * ((7 / 5 : ℝ) / U) + (2 / 135 : ℝ) * ((7 / 5 : ℝ) ^ 3 / U)) := by
      dsimp only [FL]
      rw [mul_div_assoc (83 / 500 : ℝ), mul_div_assoc (1 / 90 : ℝ), hr1, hr2,
        mul_div_assoc (83 / 250 : ℝ), mul_div_assoc (2 / 135 : ℝ), hr3, hr4,
        show -1 / aU = -(1 / aU) by ring, hr7]
      ring
    have hFR_simp : FR aU =
        -Aq * (1 / (2 * (7 / 5 : ℝ) ^ 2)) - B * (Real.log aU + 1 / 2) * (1 / (2 * (7 / 5 : ℝ) ^ 2)) -
        0.35 * (1 / (3 * (7 / 5 : ℝ) ^ 3) / U) := by
      dsimp only [FR]
      rw [mul_sub, mul_sub, show U ^ 2 * (-Aq / (2 * aU ^ 2)) = -Aq * (U ^ 2 / (2 * aU ^ 2)) by ring,
        show U ^ 2 * (B * (Real.log aU + 1 / 2) / (2 * aU ^ 2)) = B * (Real.log aU + 1 / 2) * (U ^ 2 / (2 * aU ^ 2)) by ring,
        show U ^ 2 * (0.35 / (3 * aU ^ 3)) = 0.35 * (U ^ 2 / (3 * aU ^ 3)) by ring, hr5, hr6]
    have halg : FL aU - FR aU =
        Aq * Real.log aU + B * ((Real.log aU) ^ 2 / 2) +
        (-151999 / 5512500 : ℝ) * (Aq + B * Real.log aU) + (770537 / 2756250 : ℝ) * B +
        (-0.35 * (1 / (7 / 5) + (83 / 250) * (7 / 5) - (2 / 135) * (7 / 5) ^ 3 - 1 / (3 * (7 / 5) ^ 3))) / U := by
      rw [hFL_simp, hFR_simp]; ring
    rw [halg]
    have hneg : (-0.35 * (1 / (7 / 5 : ℝ) + (83 / 250) * (7 / 5) - (2 / 135) * (7 / 5) ^ 3 - 1 / (3 * (7 / 5) ^ 3))) / U ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by norm_num) hU0.le
    linarith only [hneg]
  have hlogaU_eq : Real.log aU = L + Real.log (7 / 5) := by
    dsimp [aU, L]; rw [Real.log_mul (by norm_num) hU0.ne', add_comm]
  rw [hlogaU_eq] at hF_aU_ub
  set la : ℝ := Real.log (7 / 5)
  set l60 : ℝ := Real.log 60
  set Sc : ℝ := -151999 / 5512500
  set S0 : ℝ := 770537 / 2756250
  have hcomb :
      (1 / 60 : ℝ) * (0.7 * Q + 0.7 * l60 + 13) + (0.00003 * Q + 0.0008) +
      (Aq * (L + la) + B * ((L + la) ^ 2 / 2) + Sc * (Aq + B * (L + la)) + S0 * B) +
      (-Aq * l60 - B * (l60 ^ 2 / 2) + 0.35 / 60 + 0.000003 * Q + 0.00001) =
      (1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * Q * L +
      ((la - K0 + Sc) / Real.pi) * L +
      ((la - l60 + Sc) / Real.pi + 0.7 / 60 + 0.000033) * Q +
      ((la ^ 2 / 2 - l60 ^ 2 / 2 + K0 * (l60 - la) + (-Sc) * (K0 - la) + S0) / Real.pi +
        0.35 / 60 + (0.7 * l60 + 13) / 60 + 0.00081) := by
    dsimp [Aq, B]; ring
  have hcoefL : (la - K0 + Sc) / Real.pi ≤ -0.4865 := by
    have hnum : la - K0 + Sc ≤ 0.336479 - 1.8377 + Sc := by linarith only [hlog75_bnds.2, hK0_bnds.1]
    have hnum_neg : 0.336479 - 1.8377 + Sc ≤ 0 := by dsimp [Sc]; norm_num
    have h1 : (la - K0 + Sc) / Real.pi ≤ (0.336479 - 1.8377 + Sc) / Real.pi :=
      div_le_div_of_nonneg_right hnum Real.pi_pos.le
    have h2 : (0.336479 - 1.8377 + Sc) / Real.pi ≤ (0.336479 - 1.8377 + Sc) / 3.1416 := by
      have ha1 : (0.336479 - 1.8377 + Sc) / Real.pi = (1 / Real.pi) * (0.336479 - 1.8377 + Sc) := by ring
      have ha2 : (0.336479 - 1.8377 + Sc) / 3.1416 = (1 / 3.1416) * (0.336479 - 1.8377 + Sc) := by ring
      nlinarith only [hinv_pi_lo, hnum_neg, ha1, ha2]
    dsimp [Sc] at h2 ⊢; linarith only [h1, h2]
  have hcoefQ : (la - l60 + Sc) / Real.pi + 0.7 / 60 + 0.000033 ≤ -1.1930 := by
    have hnum : la - l60 + Sc ≤ 0.336479 - 4.094337 + Sc := by linarith only [hlog75_bnds.2, hlog60_bnds.1]
    have hnum_neg : 0.336479 - 4.094337 + Sc ≤ 0 := by dsimp [Sc]; norm_num
    have h1 : (la - l60 + Sc) / Real.pi ≤ (0.336479 - 4.094337 + Sc) / Real.pi :=
      div_le_div_of_nonneg_right hnum Real.pi_pos.le
    have h2 : (0.336479 - 4.094337 + Sc) / Real.pi ≤ (0.336479 - 4.094337 + Sc) / 3.1416 := by
      have ha1 : (0.336479 - 4.094337 + Sc) / Real.pi = (1 / Real.pi) * (0.336479 - 4.094337 + Sc) := by ring
      have ha2 : (0.336479 - 4.094337 + Sc) / 3.1416 = (1 / 3.1416) * (0.336479 - 4.094337 + Sc) := by ring
      nlinarith only [hinv_pi_lo, hnum_neg, ha1, ha2]
    dsimp [Sc] at h2 ⊢; linarith only [h1, h2]
  have hcoef0 : (la ^ 2 / 2 - l60 ^ 2 / 2 + K0 * (l60 - la) + (-Sc) * (K0 - la) + S0) / Real.pi +
      0.35 / 60 + (0.7 * l60 + 13) / 60 + 0.00081 ≤ -0.0760 := by
    have hla2 : la ^ 2 ≤ 0.336479 ^ 2 := by nlinarith only [hlog75_bnds.1, hlog75_bnds.2]
    have hl602 : 4.094337 ^ 2 ≤ l60 ^ 2 := by nlinarith only [hlog60_bnds.1]
    have hKmul : K0 * (l60 - la) ≤ 1.8380 * (4.094352 - 0.336463) := by
      nlinarith only [hK0_bnds.1, hK0_bnds.2, hlog60_bnds.1, hlog60_bnds.2, hlog75_bnds.1, hlog75_bnds.2]
    have hSmul : (-Sc) * (K0 - la) ≤ (-Sc) * (1.8380 - 0.336463) := by
      have hSc_nn : 0 ≤ -Sc := by dsimp [Sc]; norm_num
      nlinarith only [hSc_nn, hK0_bnds.2, hlog75_bnds.1]
    have hnum : la ^ 2 / 2 - l60 ^ 2 / 2 + K0 * (l60 - la) + (-Sc) * (K0 - la) + S0 ≤ -1.097 := by
      dsimp [Sc, S0] at hSmul ⊢; linarith only [hla2, hl602, hKmul, hSmul]
    have hdiv : (la ^ 2 / 2 - l60 ^ 2 / 2 + K0 * (l60 - la) + (-Sc) * (K0 - la) + S0) / Real.pi ≤ -1.097 / 3.1416 := by
      calc _ ≤ (-1.097 : ℝ) / Real.pi := div_le_div_of_nonneg_right hnum Real.pi_pos.le
        _ ≤ (-1.097 : ℝ) / 3.1416 := by
          have ha1 : (-1.097 : ℝ) / Real.pi = (1 / Real.pi) * (-1.097) := by ring
          have ha2 : (-1.097 : ℝ) / 3.1416 = (1 / 3.1416) * (-1.097) := by ring
          nlinarith only [hinv_pi_lo, ha1, ha2]
    linarith only [hdiv, hlog60_bnds.2]
  have hL_term : ((la - K0 + Sc) / Real.pi) * L ≤ -0.4865 * L := mul_le_mul_of_nonneg_right hcoefL hL_nn
  have hQ_term : ((la - l60 + Sc) / Real.pi + 0.7 / 60 + 0.000033) * Q ≤ -1.1930 * Q := mul_le_mul_of_nonneg_right hcoefQ hQ_nn
  linarith only [hst, hFR_T_np, hbd1, hbd2, hFL60_lb, hF_aU_ub, hcomb, hL_term, hQ_term, hcoef0]

private lemma tail_H_one_pole_lb {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {T : ℝ} (hT : 10 ^ 12 ≤ T)
    (Z : Finset ℂ) (hZ : ∀ ρ, ρ ∈ Z ↔ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T ∧ χ.LFunction ρ = 0)
    {a at_lo : ℝ} (ha0 : 0 < a) (ha50 : a ≤ 50)
    (hat_lo : at_lo ≤ Real.arctan (a / 60)) (hat_pos : 1 / 10 ^ 8 ≤ at_lo) :
    let h60 := a / (a ^ 2 + 3600)
    ((at_lo - 1 / 10 ^ 9) / 3.1416 - 0.7 * h60) * Real.log (q : ℝ) +
    (-h60 * (0.7 * 4.094352 + 13) + ((4.094337 - 1.8380) / 3.1416) * (at_lo - 1 / 10 ^ 9) +
      (a * 60 / (3.1416 * (a ^ 2 + 3600))) * (1 - 1 / 10000) - 0.35 * a / 7200) ≤
    ∑ ρ ∈ Z.filter (fun ρ => 60 < |ρ.im|), (analyticOrderNatAt χ.LFunction ρ : ℝ) * (a / (a ^ 2 + |ρ.im| ^ 2)) := by
  classical
  intro h60
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
  have h60T : (60 : ℝ) ≤ T := by linarith
  set Q : ℝ := Real.log (q : ℝ)
  set K0 : ℝ := Real.log (2 * Real.pi)
  have hQ_nn : 0 ≤ Q := Real.log_nonneg hq1
  have hK0_bnds : (1.8377 : ℝ) ≤ K0 ∧ K0 ≤ 1.8380 := by
    obtain ⟨h1, h2⟩ := log_two_pi_e_bounds
    have heq : Real.log (2 * Real.pi * Real.exp 1) = K0 + 1 := by
      dsimp [K0]; rw [Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
    constructor <;> linarith
  have hlog60_bnds : (4.094337 : ℝ) ≤ Real.log 60 ∧ Real.log 60 ≤ 4.094352 := by
    have h := logLo_le_log_le_logHi (n := 60) (by norm_num)
    have hlo : 4094337 ≤ logLo 60 := by decide +kernel
    have hhi : logHi 60 ≤ 4094352 := by decide +kernel
    have h1 : (4094337 : ℝ) ≤ (logLo 60 : ℝ) := by exact_mod_cast hlo
    have h2 : (logHi 60 : ℝ) ≤ 4094352 := by exact_mod_cast hhi
    push_cast at h
    constructor <;> linarith
  have hpi_hi : Real.pi ≤ 3.1416 := Real.pi_lt_d4.le
  have harctan_le : ∀ x : ℝ, 0 ≤ x → Real.arctan x ≤ x := by
    intro x hx
    have hm : MonotoneOn (fun t : ℝ => t - Real.arctan t) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (continuous_id.sub Real.continuous_arctan).continuousOn
        (fun t _ => ((hasDerivAt_id' t).sub (Real.hasDerivAt_arctan t)).differentiableAt.differentiableWithinAt)
        fun t _ => ?_
      have hder : HasDerivAt (fun r : ℝ => r - Real.arctan r) (1 - 1 / (1 + t ^ 2)) t :=
        (hasDerivAt_id' t).sub (Real.hasDerivAt_arctan t)
      rw [hder.deriv]
      have hpos : 0 < 1 + t ^ 2 := by positivity
      have : 1 - 1 / (1 + t ^ 2) = t ^ 2 / (1 + t ^ 2) := by field_simp [hpos.ne']; ring
      rw [this]; positivity
    have h0 := hm Set.self_mem_Ici hx hx
    simp at h0; linarith
  have hflt_eq : Z.filter (fun ρ => 60 < |ρ.im| ∧ |ρ.im| ≤ T) = Z.filter (fun ρ => 60 < |ρ.im|) := by
    ext ρ; simp only [Finset.mem_filter]
    exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, ((hZ ρ).mp h1).2.2.1⟩⟩
  let g : ℝ → ℝ := fun t => a / (a ^ 2 + t ^ 2)
  let g' : ℝ → ℝ := fun t => -2 * a * t / (a ^ 2 + t ^ 2) ^ 2
  have hg_d : ∀ t ∈ Set.Icc (60 : ℝ) T, HasDerivAt g (g' t) t := by
    intro t ht
    have hden : a ^ 2 + t ^ 2 ≠ 0 := by positivity
    have hd := (hasDerivAt_const t a).div ((hasDerivAt_const t (a ^ 2)).add (hasDerivAt_pow 2 t)) hden
    exact hd.congr_deriv (by dsimp [g']; field_simp [hden]; ring)
  have hg'_c : ContinuousOn g' (Set.Icc (60 : ℝ) T) :=
    (continuousOn_const.mul continuousOn_id).div
      ((continuousOn_const.add (continuousOn_pow 2)).pow 2) fun t ht => by
        change (a ^ 2 + t ^ 2) ^ 2 ≠ 0; positivity
  have hgnn : ∀ t ∈ Set.Icc (60 : ℝ) T, 0 ≤ g t := fun t _ => by dsimp [g]; positivity
  have hg'np : ∀ t ∈ Set.Icc (60 : ℝ) T, g' t ≤ 0 := fun t ht => by
    dsimp [g']; have : 0 < t := by linarith [ht.1]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
  have hlb := (stieltjes_nCount_bounds χ hχ (by norm_num) h60T le_rfl Z hZ hg_d hg'_c hgnn hg'np).1
  rw [hflt_eq] at hlb
  set Cq : ℝ := (Q + Real.log 60 - K0) / Real.pi
  have hCq_pos : 0 < Cq := div_pos (by linarith [hQ_nn, hlog60_bnds.1, hK0_bnds.2]) Real.pi_pos
  set c_log : ℝ := 3600 * a / (a ^ 2 + 3600)
  have hclog_nn : 0 ≤ c_log := by dsimp [c_log]; positivity
  let lowFn : ℝ → ℝ := fun t =>
    Cq * g t + (c_log / Real.pi) * (Real.log (t / 60) / t ^ 2) - 0.35 * a / t ^ 3
  have hpt_le : ∀ t ∈ Set.Icc (60 : ℝ) T,
      lowFn t ≤ g t * ((1 / Real.pi) * (Real.log ((q : ℝ) * t) - Real.log (2 * Real.pi)) - 0.35 / t) := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hlog_split : (1 / Real.pi) * (Real.log ((q : ℝ) * t) - Real.log (2 * Real.pi)) =
        Cq + (1 / Real.pi) * Real.log (t / 60) := by
      have h1 : Real.log ((q : ℝ) * t) = Q + Real.log 60 + Real.log (t / 60) := by
        rw [Real.log_mul hq0.ne' ht0.ne', Real.log_div ht0.ne' (by norm_num)]; ring
      rw [h1]; dsimp [Cq, K0]; ring
    rw [hlog_split]
    have hlog_nn : 0 ≤ Real.log (t / 60) := Real.log_nonneg (by rw [one_le_div (by norm_num)]; exact ht.1)
    have h_g_lb : c_log / t ^ 2 ≤ g t := by
      dsimp [c_log, g]
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have ht2 : (3600 : ℝ) ≤ t ^ 2 := by nlinarith only [ht.1]
      have ha3 : 0 ≤ a ^ 3 := pow_nonneg ha0.le 3
      nlinarith only [ht2, ha3]
    have h_g_ub : g t ≤ a / t ^ 2 := by
      dsimp [g]; exact div_le_div_of_nonneg_left ha0.le (by positivity) (by linarith [sq_nonneg a])
    have h1 : (c_log / Real.pi) * (Real.log (t / 60) / t ^ 2) ≤ g t * ((1 / Real.pi) * Real.log (t / 60)) := by
      have : (c_log / Real.pi) * (Real.log (t / 60) / t ^ 2) = (c_log / t ^ 2) * ((1 / Real.pi) * Real.log (t / 60)) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right h_g_lb (by positivity)
    have h2 : g t * (0.35 / t) ≤ 0.35 * a / t ^ 3 := by
      calc g t * (0.35 / t) ≤ (a / t ^ 2) * (0.35 / t) := mul_le_mul_of_nonneg_right h_g_ub (by positivity)
        _ = 0.35 * a / t ^ 3 := by ring
    dsimp [lowFn]; linarith
  have hlow_cont : ContinuousOn lowFn (Set.Icc 60 T) := by
    have hc1 : ContinuousOn g (Set.Icc 60 T) := fun t ht => (hg_d t ht).continuousAt.continuousWithinAt
    have hc2 : ContinuousOn (fun t : ℝ => Real.log (t / 60) / t ^ 2) (Set.Icc 60 T) :=
      ((continuousOn_id.div_const 60).log fun t ht => by
        change t / 60 ≠ 0; linarith [ht.1]).div (continuousOn_pow 2)
        fun t ht => pow_ne_zero 2 (by linarith [ht.1])
    have hc3 : ContinuousOn (fun t : ℝ => 0.35 * a / t ^ 3) (Set.Icc 60 T) :=
      continuousOn_const.div (continuousOn_pow 3) fun t ht => pow_ne_zero 3 (by linarith [ht.1])
    exact ((continuousOn_const.mul hc1).add (continuousOn_const.mul hc2)).sub hc3
  have hrhs_cont : ContinuousOn (fun t : ℝ => g t * ((1 / Real.pi) * (Real.log ((q : ℝ) * t) - Real.log (2 * Real.pi)) - 0.35 / t)) (Set.Icc 60 T) := by
    have hc1 : ContinuousOn g (Set.Icc 60 T) := fun t ht => (hg_d t ht).continuousAt.continuousWithinAt
    have hc2 : ContinuousOn (fun t : ℝ => (1 / Real.pi) * (Real.log ((q : ℝ) * t) - Real.log (2 * Real.pi)) - 0.35 / t) (Set.Icc 60 T) :=
      (continuousOn_const.mul (((continuousOn_const.mul continuousOn_id).log fun t ht => by
        change (q : ℝ) * t ≠ 0
        have ht0 : 0 < t := by linarith only [ht.1]
        positivity).sub continuousOn_const)).sub
        (continuousOn_const.div continuousOn_id fun t ht => by linarith only [ht.1])
    exact hc1.mul hc2
  have hint_mono := intervalIntegral.integral_mono_on (μ := volume) h60T
    (hlow_cont.intervalIntegrable_of_Icc h60T) (hrhs_cont.intervalIntegrable_of_Icc h60T) hpt_le
  let Flow : ℝ → ℝ := fun t =>
    Cq * (-Real.arctan (a / t)) + (c_log / Real.pi) * (-(1 + Real.log (t / 60)) / t) + 0.35 * a / (2 * t ^ 2)
  have hFlow_int : (∫ t in (60 : ℝ)..T, lowFn t) = Flow T - Flow 60 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Flow) (fun t ht => ?_) (hlow_cont.intervalIntegrable_of_Icc h60T)
    rw [Set.uIcc_of_le h60T] at ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hd_at : HasDerivAt (fun r : ℝ => -Real.arctan (a / r)) (a / (a ^ 2 + t ^ 2)) t := by
      have h1 : HasDerivAt (fun r : ℝ => a / r) (-a / t ^ 2) t :=
        ((hasDerivAt_const t a).div (hasDerivAt_id' t) ht0.ne').congr_deriv (by ring)
      have h2 := ((Real.hasDerivAt_arctan (a / t)).comp t h1).neg
      refine h2.congr_deriv ?_
      have hden1 : 1 + (a / t) ^ 2 ≠ 0 := by positivity
      have hden2 : a ^ 2 + t ^ 2 ≠ 0 := by positivity
      field_simp [ht0.ne', hden1, hden2]; ring
    have hd_log : HasDerivAt (fun r : ℝ => -(1 + Real.log (r / 60)) / r) (Real.log (t / 60) / t ^ 2) t := by
      have h1 : HasDerivAt (fun r : ℝ => Real.log (r / 60)) (1 / t) t :=
        (((hasDerivAt_id' t).div_const 60).log (by positivity)).congr_deriv (by field_simp [ht0.ne'])
      have h2 := ((h1.const_add (1 : ℝ)).neg).div (hasDerivAt_id' t) ht0.ne'
      refine h2.congr_deriv ?_
      dsimp only [Pi.neg_apply]
      field_simp [ht0.ne']; ring
    have hd_pow : HasDerivAt (fun r : ℝ => 0.35 * a / (2 * r ^ 2)) (-0.35 * a / t ^ 3) t := by
      have := (hasDerivAt_const t (0.35 * a)).div ((hasDerivAt_pow 2 t).const_mul 2) (by positivity)
      exact this.congr_deriv (by field_simp [ht0.ne']; ring)
    exact (((hd_at.const_mul Cq).add (hd_log.const_mul (c_log / Real.pi))).add hd_pow).congr_deriv
      (by dsimp [lowFn, g]; ring)
  have hFlow_simp : Flow T - Flow 60 =
      Cq * (Real.arctan (a / 60) - Real.arctan (a / T)) +
      (c_log / Real.pi) * (1 / 60 - (1 + Real.log (T / 60)) / T) +
      (0.35 * a / (2 * T ^ 2) - 0.35 * a / 7200) := by
    dsimp [Flow]; rw [show (60 : ℝ) / 60 = 1 by norm_num, Real.log_one]; ring
  have hterm1 : ((at_lo - 1 / 10 ^ 9) / 3.1416) * (Q + 4.094337 - 1.8380) ≤
      Cq * (Real.arctan (a / 60) - Real.arctan (a / T)) := by
    have hat_T : Real.arctan (a / T) ≤ 1 / 10 ^ 9 := by
      have h1 := harctan_le (a / T) (by positivity)
      have h2 : a / T ≤ 50 / (10 ^ 12 : ℝ) := by
        calc a / T ≤ 50 / T := by gcongr
          _ ≤ 50 / (10 ^ 12 : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hT
      linarith
    have hdiff_at : at_lo - 1 / 10 ^ 9 ≤ Real.arctan (a / 60) - Real.arctan (a / T) := by linarith
    have hCq_lb : (Q + 4.094337 - 1.8380) / 3.1416 ≤ Cq := by
      dsimp [Cq]
      calc (Q + 4.094337 - 1.8380) / 3.1416 ≤ (Q + Real.log 60 - K0) / 3.1416 :=
            div_le_div_of_nonneg_right (by linarith only [hlog60_bnds.1, hK0_bnds.2]) (by norm_num)
        _ ≤ (Q + Real.log 60 - K0) / Real.pi :=
            div_le_div_of_nonneg_left (by linarith only [hQ_nn, hlog60_bnds.1, hK0_bnds.2]) Real.pi_pos hpi_hi
    have hmul := mul_le_mul hCq_lb hdiff_at (by linarith only [hat_pos]) hCq_pos.le
    linarith only [hmul, show (Q + 4.094337 - 1.8380) / 3.1416 * (at_lo - 1 / 10 ^ 9) =
        ((at_lo - 1 / 10 ^ 9) / 3.1416) * (Q + 4.094337 - 1.8380) by ring]
  have hterm2 : (a * 60 / (3.1416 * (a ^ 2 + 3600))) * (1 - 1 / 10000) ≤
      (c_log / Real.pi) * (1 / 60 - (1 + Real.log (T / 60)) / T) := by
    have hlogT_ub : (1 + Real.log (T / 60)) / T ≤ 1 / (60 * 10000 : ℝ) := by
      have hs_pos : 0 < Real.sqrt (T / 60) := Real.sqrt_pos.mpr (by positivity)
      have hsq : Real.sqrt (T / 60) ^ 2 = T / 60 := Real.sq_sqrt (by positivity)
      have hl : Real.log (T / 60) = 2 * Real.log (Real.sqrt (T / 60)) := by
        conv_lhs => rw [← hsq]
        rw [Real.log_pow]; norm_num
      have hl2 : Real.log (Real.sqrt (T / 60)) ≤ Real.sqrt (T / 60) - 1 := Real.log_le_sub_one_of_pos hs_pos
      have h1 : 1 + Real.log (T / 60) ≤ 2 * Real.sqrt (T / 60) := by linarith
      have hTbig : (10 ^ 12 : ℝ) ≤ T := hT
      have hsq_ge : (120000 : ℝ) ≤ Real.sqrt (T / 60) := Real.le_sqrt_of_sq_le (by linarith)
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : 2 * Real.sqrt (T / 60) * (60 * 10000 : ℝ) ≤ T := by
        have : T = 60 * Real.sqrt (T / 60) ^ 2 := by linarith
        nlinarith
      linarith
    have h2 : (1 / 60 : ℝ) * (1 - 1 / 10000) ≤ 1 / 60 - (1 + Real.log (T / 60)) / T := by linarith
    have hc_lb : c_log / 3.1416 ≤ c_log / Real.pi := div_le_div_of_nonneg_left hclog_nn Real.pi_pos hpi_hi
    have hmul := mul_le_mul hc_lb h2 (by norm_num) (div_nonneg hclog_nn Real.pi_pos.le)
    have heq : (c_log / 3.1416) * ((1 / 60 : ℝ) * (1 - 1 / 10000)) =
        (a * 60 / (3.1416 * (a ^ 2 + 3600))) * (1 - 1 / 10000) := by
      dsimp [c_log]; field_simp [show a ^ 2 + 3600 ≠ 0 by positivity]; ring
    linarith only [hmul, heq]
  have hterm3 : -0.35 * a / 7200 ≤ 0.35 * a / (2 * T ^ 2) - 0.35 * a / 7200 := by
    have : 0 ≤ 0.35 * a / (2 * T ^ 2) := by positivity
    linarith
  have hbd_a : -h60 * (0.7 * Q + 0.7 * 4.094352 + 13) ≤ -g 60 * (0.7 * Real.log ((q : ℝ) * 60) + 13) := by
    have hg60 : g 60 = h60 := by dsimp [g, h60]; norm_num
    rw [hg60, Real.log_mul hq0.ne' (by norm_num)]
    have hh60 : 0 ≤ h60 := by dsimp [h60]; positivity
    nlinarith [hlog60_bnds.2]
  have hgoal_alg :
      ((at_lo - 1 / 10 ^ 9) / 3.1416 - 0.7 * h60) * Q +
      (-h60 * (0.7 * 4.094352 + 13) + ((4.094337 - 1.8380) / 3.1416) * (at_lo - 1 / 10 ^ 9) +
        (a * 60 / (3.1416 * (a ^ 2 + 3600))) * (1 - 1 / 10000) - 0.35 * a / 7200) =
      -h60 * (0.7 * Q + 0.7 * 4.094352 + 13) +
      ((at_lo - 1 / 10 ^ 9) / 3.1416) * (Q + 4.094337 - 1.8380) +
      (a * 60 / (3.1416 * (a ^ 2 + 3600))) * (1 - 1 / 10000) +
      (-0.35 * a / 7200) := by ring
  linarith only [hlb, hint_mono, hFlow_int, hFlow_simp, hterm1, hterm2, hterm3, hbd_a, hgoal_alg]

private lemma tail_H_lower_3line_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {T : ℝ} (hT : 10 ^ 12 ≤ T)
    (Z : Finset ℂ) (hZ : ∀ ρ, ρ ∈ Z ↔ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T ∧ χ.LFunction ρ = 0) :
    0.4210 * Real.log (q : ℝ) + 1.0260 ≤
      ∑ ρ ∈ Z.filter (fun ρ => 60 < |ρ.im|), (analyticOrderNatAt χ.LFunction ρ : ℝ) * H_poles |ρ.im| := by
  classical
  have hQ_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q))
  have hat0 : (12499 / 1000000 : ℝ) ≤ Real.arctan ((3 / 4 : ℝ) / 60) := by
    have h := arctan_ge_poly12 (x := (3 / 4 : ℝ) / 60) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h; norm_num at h; linarith
  have hat1 : (20821 / 500000 : ℝ) ≤ Real.arctan ((5 / 2 : ℝ) / 60) := by
    have h := arctan_ge_poly12 (x := (5 / 2 : ℝ) / 60) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h; norm_num at h; linarith
  have hat2 : (62177 / 500000 : ℝ) ≤ Real.arctan ((15 / 2 : ℝ) / 60) := by
    have h := arctan_ge_poly12 (x := (15 / 2 : ℝ) / 60) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h; norm_num at h; linarith
  have hat3 : (689599 / 1000000 : ℝ) ≤ Real.arctan ((99 / 2 : ℝ) / 60) := by
    have h := arctan_ge_poly12 (x := (99 / 2 : ℝ) / 60) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h; norm_num at h; linarith
  have hp0 := tail_H_one_pole_lb χ hχ hT Z hZ (a := 3 / 4) (at_lo := 12499 / 1000000) (by norm_num) (by norm_num) hat0 (by norm_num)
  have hp1 := tail_H_one_pole_lb χ hχ hT Z hZ (a := 5 / 2) (at_lo := 20821 / 500000) (by norm_num) (by norm_num) hat1 (by norm_num)
  have hp2 := tail_H_one_pole_lb χ hχ hT Z hZ (a := 15 / 2) (at_lo := 62177 / 500000) (by norm_num) (by norm_num) hat2 (by norm_num)
  have hp3 := tail_H_one_pole_lb χ hχ hT Z hZ (a := 99 / 2) (at_lo := 689599 / 1000000) (by norm_num) (by norm_num) hat3 (by norm_num)
  have hsum_poles :
      ∑ ρ ∈ Z.filter (fun ρ => 60 < |ρ.im|), (analyticOrderNatAt χ.LFunction ρ : ℝ) * H_poles |ρ.im| =
      (1227 / 1000 : ℝ) * (∑ ρ ∈ Z.filter (fun ρ => 60 < |ρ.im|), (analyticOrderNatAt χ.LFunction ρ : ℝ) * ((3 / 4 : ℝ) / ((3 / 4 : ℝ) ^ 2 + |ρ.im| ^ 2))) +
      (573 / 1000 : ℝ) * (∑ ρ ∈ Z.filter (fun ρ => 60 < |ρ.im|), (analyticOrderNatAt χ.LFunction ρ : ℝ) * ((5 / 2 : ℝ) / ((5 / 2 : ℝ) ^ 2 + |ρ.im| ^ 2))) +
      (937 / 1000 : ℝ) * (∑ ρ ∈ Z.filter (fun ρ => 60 < |ρ.im|), (analyticOrderNatAt χ.LFunction ρ : ℝ) * ((15 / 2 : ℝ) / ((15 / 2 : ℝ) ^ 2 + |ρ.im| ^ 2))) +
      (1747 / 1000 : ℝ) * (∑ ρ ∈ Z.filter (fun ρ => 60 < |ρ.im|), (analyticOrderNatAt χ.LFunction ρ : ℝ) * ((99 / 2 : ℝ) / ((99 / 2 : ℝ) ^ 2 + |ρ.im| ^ 2))) := by
    simp only [H_poles, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ρ _ => by ring
  rw [hsum_poles]
  dsimp only at hp0 hp1 hp2 hp3
  norm_num [sq_abs] at hp0 hp1 hp2 hp3 ⊢
  linarith only [hp0, hp1, hp2, hp3, hQ_nn]

/-! ### Part 5: All-Character Hadamard 4-Pole Bound & Unified Slab Verifier -/

private def harmLo (p q : ℕ) : ℕ :=
  ∑ j ∈ Finset.range 60, (10 ^ 9 * q) / (p + j * q)

private def digUb1e9 (p q : ℕ) : ℤ :=
  1000 * (logHi (p + 60 * q) : ℤ) - 1000 * (logLo q : ℤ) - (harmLo p q : ℤ)

private lemma digUb1e9_checks :
    digUb1e9 5 8 + digUb1e9 9 8 ≤ -1824688000 ∧
    digUb1e9 3 2 + digUb1e9 2 1 ≤ 475556000 ∧
    digUb1e9 4 1 + digUb1e9 9 2 ≤ 2660636000 ∧
    digUb1e9 25 1 + digUb1e9 51 2 ≤ 6429480000 := by decide +kernel

def primePoleSum (d : ℕ) : ℝ :=
  ∑ p ∈ d.divisors.filter Nat.Prime,
    if 2 < (divOut p 7 d).totient then
      (((divOut p 7 d).totient - 2 : ℕ) : ℝ) * Real.log (p : ℝ) *
        ((1227 / 1000 : ℝ) / ((131 / 100 : ℝ) * (p : ℝ) - 1) +
         (573 / 1000 : ℝ) / ((p : ℝ) ^ 3 - 1) +
         ((937 + 1747) / 1000 : ℝ) / ((p : ℝ) ^ 8 - 1))
    else 0

private lemma all_char_hadamard_4pole_bound (hGRH : GRHHyp) {d : ℕ} [NeZero d]
    (hd3 : 3 ≤ d) (hd2pow : d = 4 ∨ d = 8 ∨ d = 16 ∨ d = 32 ∨ d = 64) (hd100 : d ≤ 100)
    (Z : DirichletCharacter ℂ d → Finset ℂ)
    (hZ : ∀ χ : DirichletCharacter ℂ d, ∀ s ∈ Z χ,
      0 < s.re ∧ s.re < 1 ∧
      (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
       χ.primitiveCharacter.LFunction s = 0)) :
    ∑ χ : DirichletCharacter ℂ d,
      (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
       ∑ s ∈ Z χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction s : ℝ) * H_poles |s.im|) ≤
      (2242 / 1000 : ℝ) * ((∑ f ∈ d.divisors, (phiPrimInt f : ℝ) * Real.log (f : ℝ)) - (d.totient : ℝ) * Real.log Real.pi) +
      (d.totient : ℝ) * (293973 / 100000 : ℝ) + (6688676 / 1000000 : ℝ) + primePoleSum d := by
  classical
  have hL1 : ∀ {m : ℕ} [NeZero m], m = 1 → ∀ ψ : DirichletCharacter ℂ m, ψ.LFunction = riemannZeta := by
    intro m _ hm ψ
    subst hm
    have hψ : ψ = 1 := by ext x; rw [Subsingleton.elim x 1]; simp
    rw [hψ]; exact DirichletCharacter.LFunction_modOne_eq
  have heven_prim : ∀ χ : DirichletCharacter ℂ d,
      (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩; χ.primitiveCharacter.Even ↔ χ.Even) := by
    intro χ
    have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    have hd1 : 1 ≤ d := by omega
    have hcop : Nat.Coprime (d - 1) d := by
      rw [Nat.coprime_self_sub_left hd1]; exact Nat.coprime_one_left d
    have hneg_eq : χ.primitiveCharacter (-1 : ZMod χ.conductor) = χ (-1 : ZMod d) := by
      have h1 : ((d - 1 : ℕ) : ZMod d) = (-1 : ZMod d) := by
        rw [Nat.cast_sub hd1, ZMod.natCast_self, zero_sub, Nat.cast_one]
      have h2 : ((d - 1 : ℕ) : ZMod χ.conductor) = (-1 : ZMod χ.conductor) := by
        rw [Nat.cast_sub hd1, (ZMod.natCast_eq_zero_iff d χ.conductor).mpr χ.conductor_dvd_level,
          zero_sub, Nat.cast_one]
      rw [← h1, ← h2]
      simpa using χ.primitiveCharacter_apply_of_isCoprime hcop.isCoprime
    change χ.primitiveCharacter (-1 : ZMod χ.conductor) = 1 ↔ χ (-1 : ZMod d) = 1
    rw [hneg_eq]
  -- Single-pole all-character bound
  have h_pole_all : ∀ a : ℝ, 1 / 2 < a →
      ∑ χ : DirichletCharacter ℂ d,
        (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
         ∑ s ∈ Z χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction s : ℝ) * (a / (a ^ 2 + |s.im| ^ 2))) ≤
        (1 / 2) * ((∑ f ∈ d.divisors, (phiPrimInt f : ℝ) * Real.log (f : ℝ)) - (d.totient : ℝ) * Real.log Real.pi) +
        (d.totient : ℝ) * ((1 / 4) * ((Complex.digamma (((1 / 2 + a) / 2 : ℝ) : ℂ)).re +
          (Complex.digamma (((3 / 2 + a) / 2 : ℝ) : ℂ)).re)) +
        (1 / (a - 1 / 2) + 1 / (a + 1 / 2)) +
        ∑ p ∈ d.primeFactors, (((d / p ^ d.factorization p).totient : ℝ) - 2) *
          (Real.log (p : ℝ) / ((p : ℝ) ^ (1 / 2 + a) - 1)) := by
    intro a ha
    have hper : ∀ χ : DirichletCharacter ℂ d,
        (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
         ∑ s ∈ Z χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction s : ℝ) * (a / (a ^ 2 + |s.im| ^ 2))) ≤
        (1 / 2) * (Real.log (χ.conductor : ℝ) - Real.log Real.pi) +
        (1 / 2) * (Complex.digamma (((1 / 2 + a + if χ.Even then (0 : ℝ) else 1) / 2 : ℝ) : ℂ)).re +
        (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
         (logDeriv χ.primitiveCharacter.LFunction ((1 / 2 + a : ℝ) : ℂ)).re) +
        (if χ = 1 then 1 / (a - 1 / 2) + 1 / (a + 1 / 2) else 0) := by
      intro χ
      have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
      simp_rw [sq_abs]
      by_cases hχ1 : χ = 1
      · have hq1 : χ.conductor = 1 := by subst hχ1; exact DirichletCharacter.conductor_one
        have hLeq : χ.primitiveCharacter.LFunction = riemannZeta := hL1 hq1 χ.primitiveCharacter
        have hZζ : ∀ s ∈ Z χ, 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0 := fun s hs => by
          have := hZ χ s hs; rwa [hLeq] at this
        have hζ := hadamard_riemannZeta hGRH ha (Z χ) hZζ
        have hev1 : χ.Even := by
          subst hχ1
          change (1 : DirichletCharacter ℂ d) (-1 : ZMod d) = 1
          exact MulChar.one_apply isUnit_one.neg
        rw [hLeq, hq1, Nat.cast_one, Real.log_one, zero_sub, ite_eq_left hev1, add_zero, ite_eq_left hχ1]
        linarith only [hζ]
      · have hq2 : 2 ≤ χ.conductor := two_le_conductor_of_ne_one χ hχ1
        have hprim := hadamard_primitive_dirichlet hGRH hq2 χ.primitiveCharacter χ.primitiveCharacter_isPrimitive ha
          (Z χ) (hZ χ)
        have hq0 : (0 : ℝ) < (χ.conductor : ℝ) := by exact_mod_cast (by omega : 0 < χ.conductor)
        have hlogdiv : Real.log ((χ.conductor : ℝ) / Real.pi) = Real.log (χ.conductor : ℝ) - Real.log Real.pi :=
          Real.log_div hq0.ne' Real.pi_pos.ne'
        have hev_iff : χ.primitiveCharacter.Even ↔ χ.Even := heven_prim χ
        have hite_ev : (if χ.primitiveCharacter.Even then (0 : ℝ) else 1) = if χ.Even then (0 : ℝ) else 1 := by
          by_cases h : χ.Even
          · rw [ite_eq_left (hev_iff.mpr h), ite_eq_left h]
          · rw [ite_eq_right (fun hp => h (hev_iff.mp hp)), ite_eq_right h]
        rw [hlogdiv, hite_ev] at hprim
        rw [ite_eq_right hχ1, add_zero]
        exact hprim
    have hsum_all := Finset.sum_le_sum fun χ (_ : χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d))) => hper χ
    simp only [Finset.sum_add_distrib] at hsum_all
    have hcard_univ : (Finset.univ : Finset (DirichletCharacter ℂ d)).card = d.totient := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    have ht1 : ∑ χ : DirichletCharacter ℂ d, (1 / 2 : ℝ) * (Real.log (χ.conductor : ℝ) - Real.log Real.pi) =
        (1 / 2) * ((∑ f ∈ d.divisors, (phiPrimInt f : ℝ) * Real.log (f : ℝ)) - (d.totient : ℝ) * Real.log Real.pi) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, (sum_log_conductor_eq (d := d)).1,
        Finset.sum_const, hcard_univ, nsmul_eq_mul]
    have ht2 : ∑ χ : DirichletCharacter ℂ d,
          (1 / 2 : ℝ) * (Complex.digamma (((1 / 2 + a + if χ.Even then (0 : ℝ) else 1) / 2 : ℝ) : ℂ)).re =
        (d.totient : ℝ) * ((1 / 4) * ((Complex.digamma (((1 / 2 + a) / 2 : ℝ) : ℂ)).re +
          (Complex.digamma (((3 / 2 + a) / 2 : ℝ) : ℂ)).re)) := by
      obtain ⟨hcE, hcO, h2φ⟩ := card_even_odd_char (d := d) hd3
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun χ : DirichletCharacter ℂ d => χ.Even)]
      have hE_sum : ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.Even),
            (1 / 2 : ℝ) * (Complex.digamma (((1 / 2 + a + if χ.Even then (0 : ℝ) else 1) / 2 : ℝ) : ℂ)).re =
          ((d.totient / 2 : ℕ) : ℝ) * ((1 / 2) * (Complex.digamma (((1 / 2 + a) / 2 : ℝ) : ℂ)).re) := by
        have hcongr : ∀ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.Even),
            (1 / 2 : ℝ) * (Complex.digamma (((1 / 2 + a + if χ.Even then (0 : ℝ) else 1) / 2 : ℝ) : ℂ)).re =
            (1 / 2 : ℝ) * (Complex.digamma (((1 / 2 + a) / 2 : ℝ) : ℂ)).re := by
          intro χ hχ; rw [ite_eq_left (Finset.mem_filter.mp hχ).2, add_zero]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hcE, nsmul_eq_mul]
      have hO_sum : ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => ¬ χ.Even),
            (1 / 2 : ℝ) * (Complex.digamma (((1 / 2 + a + if χ.Even then (0 : ℝ) else 1) / 2 : ℝ) : ℂ)).re =
          ((d.totient / 2 : ℕ) : ℝ) * ((1 / 2) * (Complex.digamma (((3 / 2 + a) / 2 : ℝ) : ℂ)).re) := by
        have hcongr : ∀ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => ¬ χ.Even),
            (1 / 2 : ℝ) * (Complex.digamma (((1 / 2 + a + if χ.Even then (0 : ℝ) else 1) / 2 : ℝ) : ℂ)).re =
            (1 / 2 : ℝ) * (Complex.digamma (((3 / 2 + a) / 2 : ℝ) : ℂ)).re := by
          intro χ hχ; rw [ite_eq_right (Finset.mem_filter.mp hχ).2]
          congr 3; ring
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hcO, nsmul_eq_mul]
      have h2φR : (2 : ℝ) * ((d.totient / 2 : ℕ) : ℝ) = (d.totient : ℝ) := by exact_mod_cast h2φ
      rw [hE_sum, hO_sum, ← h2φR]; ring
    have ht3 : ∑ χ : DirichletCharacter ℂ d,
        (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
         (logDeriv χ.primitiveCharacter.LFunction ((1 / 2 + a : ℝ) : ℂ)).re) ≤
        ∑ p ∈ d.primeFactors, (((d / p ^ d.factorization p).totient : ℝ) - 2) *
          (Real.log (p : ℝ) / ((p : ℝ) ^ (1 / 2 + a) - 1)) :=
      sum_logDeriv_prim_le (d := d) (σ := 1 / 2 + a) (by linarith)
    have ht4 : ∑ χ : DirichletCharacter ℂ d, (if χ = 1 then 1 / (a - 1 / 2) + 1 / (a + 1 / 2) else 0) =
        1 / (a - 1 / 2) + 1 / (a + 1 / 2) := by
      simp
    linarith only [hsum_all, ht1, ht2, ht3, ht4]
  -- Digamma bounds via digUb1e9
  have hdig_nat : ∀ p q : ℕ, 0 < p → 0 < q →
      (Complex.digamma (((p : ℝ) / (q : ℝ)) : ℂ)).re ≤ (digUb1e9 p q : ℝ) / (10 ^ 9 : ℝ) := by
    intro p q hp hq
    have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have h1 := digamma_re_le_shift (x := (p : ℝ) / (q : ℝ)) (by positivity) 60
    have hlog_eq : Real.log ((p : ℝ) / (q : ℝ) + (60 : ℕ)) =
        Real.log ((p + 60 * q : ℕ) : ℝ) - Real.log (q : ℝ) := by
      rw [← Real.log_div (by positivity) hqR.ne']
      congr 1; push_cast; field_simp [hqR.ne']
    have hlog_hi := (logLo_le_log_le_logHi (n := p + 60 * q) (by omega)).2
    have hlog_lo := (logLo_le_log_le_logHi (n := q) (by omega)).1
    have hharm : (harmLo p q : ℝ) / (10 ^ 9 : ℝ) ≤ ∑ j ∈ Finset.range 60, 1 / ((p : ℝ) / (q : ℝ) + (j : ℝ)) := by
      unfold harmLo
      rw [Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_le_sum fun j _ => ?_
      have hden_pos : (0 : ℝ) < (p : ℝ) + (j : ℝ) * (q : ℝ) := by positivity
      have hdm : (((10 ^ 9 * q) / (p + j * q) : ℕ) : ℝ) * ((p + j * q : ℕ) : ℝ) ≤ ((10 ^ 9 * q : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (10 ^ 9 * q) (p + j * q)
      push_cast at hdm
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have hident : ((p : ℝ) / (q : ℝ) + (j : ℝ)) * (q : ℝ) = (p : ℝ) + (j : ℝ) * (q : ℝ) := by
        field_simp [hqR.ne']
      nlinarith only [hdm, hident, hqR]
    have hdig_cast : (digUb1e9 p q : ℝ) / (10 ^ 9 : ℝ) =
        ((logHi (p + 60 * q) : ℝ) - (logLo q : ℝ)) / 1000000 - (harmLo p q : ℝ) / (10 ^ 9 : ℝ) := by
      unfold digUb1e9; push_cast; ring
    have harg : ((((p : ℝ) / (q : ℝ)) : ℝ) : ℂ) = (((p : ℝ) : ℂ) / ((q : ℝ) : ℂ)) :=
      Complex.ofReal_div (p : ℝ) (q : ℝ)
    rw [harg] at h1
    linarith only [h1, hlog_eq, hlog_hi, hlog_lo, hharm, hdig_cast]
  obtain ⟨hd0c, hd1c, hd2c, hd3c⟩ := digUb1e9_checks
  have hdig0 : (1 / 4 : ℝ) * ((Complex.digamma (((1 / 2 + (3 / 4 : ℝ)) / 2 : ℝ) : ℂ)).re +
      (Complex.digamma (((3 / 2 + (3 / 4 : ℝ)) / 2 : ℝ) : ℂ)).re) ≤ -114043 / 250000 := by
    have ha := hdig_nat 5 8 (by norm_num) (by norm_num)
    have hb := hdig_nat 9 8 (by norm_num) (by norm_num)
    have hc : (digUb1e9 5 8 : ℝ) + (digUb1e9 9 8 : ℝ) ≤ -1824688000 := by exact_mod_cast hd0c
    norm_num at ha hb ⊢; linarith only [ha, hb, hc]
  have hdig1 : (1 / 4 : ℝ) * ((Complex.digamma (((1 / 2 + (5 / 2 : ℝ)) / 2 : ℝ) : ℂ)).re +
      (Complex.digamma (((3 / 2 + (5 / 2 : ℝ)) / 2 : ℝ) : ℂ)).re) ≤ 118889 / 1000000 := by
    have ha := hdig_nat 3 2 (by norm_num) (by norm_num)
    have hb := hdig_nat 2 1 (by norm_num) (by norm_num)
    have hc : (digUb1e9 3 2 : ℝ) + (digUb1e9 2 1 : ℝ) ≤ 475556000 := by exact_mod_cast hd1c
    norm_num at ha hb ⊢; linarith only [ha, hb, hc]
  have hdig2 : (1 / 4 : ℝ) * ((Complex.digamma (((1 / 2 + (15 / 2 : ℝ)) / 2 : ℝ) : ℂ)).re +
      (Complex.digamma (((3 / 2 + (15 / 2 : ℝ)) / 2 : ℝ) : ℂ)).re) ≤ 665159 / 1000000 := by
    have ha := hdig_nat 4 1 (by norm_num) (by norm_num)
    have hb := hdig_nat 9 2 (by norm_num) (by norm_num)
    have hc : (digUb1e9 4 1 : ℝ) + (digUb1e9 9 2 : ℝ) ≤ 2660636000 := by exact_mod_cast hd2c
    norm_num at ha hb ⊢; linarith only [ha, hb, hc]
  have hdig3 : (1 / 4 : ℝ) * ((Complex.digamma (((1 / 2 + (99 / 2 : ℝ)) / 2 : ℝ) : ℂ)).re +
      (Complex.digamma (((3 / 2 + (99 / 2 : ℝ)) / 2 : ℝ) : ℂ)).re) ≤ 160737 / 100000 := by
    have ha := hdig_nat 25 1 (by norm_num) (by norm_num)
    have hb := hdig_nat 51 2 (by norm_num) (by norm_num)
    have hc : (digUb1e9 25 1 : ℝ) + (digUb1e9 51 2 : ℝ) ≤ 6429480000 := by exact_mod_cast hd3c
    norm_num at ha hb ⊢; linarith only [ha, hb, hc]
  -- Apply h_pole_all to the 4 poles
  have hp0 := h_pole_all (3 / 4) (by norm_num)
  have hp1 := h_pole_all (5 / 2) (by norm_num)
  have hp2 := h_pole_all (15 / 2) (by norm_num)
  have hp3 := h_pole_all (99 / 2) (by norm_num)
  -- Prime sum bound across the 4 poles
  have hpf_eq : d.primeFactors = d.divisors.filter Nat.Prime := by
    ext p; simp only [Nat.mem_primeFactors, Finset.mem_filter, Nat.mem_divisors]
    tauto
  have hprime_comb :
      (1227 / 1000 : ℝ) * (∑ p ∈ d.primeFactors, (((d / p ^ d.factorization p).totient : ℝ) - 2) *
        (Real.log (p : ℝ) / ((p : ℝ) ^ (1 / 2 + (3 / 4 : ℝ)) - 1))) +
      (573 / 1000 : ℝ) * (∑ p ∈ d.primeFactors, (((d / p ^ d.factorization p).totient : ℝ) - 2) *
        (Real.log (p : ℝ) / ((p : ℝ) ^ (1 / 2 + (5 / 2 : ℝ)) - 1))) +
      (937 / 1000 : ℝ) * (∑ p ∈ d.primeFactors, (((d / p ^ d.factorization p).totient : ℝ) - 2) *
        (Real.log (p : ℝ) / ((p : ℝ) ^ (1 / 2 + (15 / 2 : ℝ)) - 1))) +
      (1747 / 1000 : ℝ) * (∑ p ∈ d.primeFactors, (((d / p ^ d.factorization p).totient : ℝ) - 2) *
        (Real.log (p : ℝ) / ((p : ℝ) ^ (1 / 2 + (99 / 2 : ℝ)) - 1))) ≤
      primePoleSum d := by
    unfold primePoleSum
    rw [hpf_eq]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    have hpd : p ∣ d := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hp).1
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have hp_eq2 : p = 2 := by
      have hpow2 : p ∣ 2 ^ 6 := by
        rcases hd2pow with rfl | rfl | rfl | rfl | rfl <;> exact hpd.trans (by decide)
      exact ((Nat.Prime.dvd_iff_eq (by decide : Nat.Prime 2) hp_prime.ne_one).mp
        (hp_prime.dvd_of_dvd_pow hpow2)).symm
    subst hp_eq2
    have hdivOut_one : divOut 2 7 d = 1 := by
      rcases hd2pow with rfl | rfl | rfl | rfl | rfl <;> decide
    have hfac_one : d / 2 ^ d.factorization 2 = 1 := by
      have hpow : ∃ k, d = 2 ^ k := by
        rcases hd2pow with rfl | rfl | rfl | rfl | rfl
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
        · exact ⟨4, rfl⟩
        · exact ⟨5, rfl⟩
        · exact ⟨6, rfl⟩
      rcases hpow with ⟨k, rfl⟩
      rw [Nat.Prime.factorization_pow (by decide : Nat.Prime 2)]
      simp [Nat.div_self (by positivity : 0 < 2 ^ k)]
    rw [hdivOut_one, hfac_one]
    norm_num [Nat.totient_one]
    have hlog2_nn : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
    have h0 : 0 ≤ Real.log (2 : ℝ) / ((2 : ℝ) ^ (1 / 2 + (3 / 4 : ℝ)) - 1) := by
      have hgt : (1 : ℝ) < (2 : ℝ) ^ (1 / 2 + (3 / 4 : ℝ)) :=
        Real.one_lt_rpow (by norm_num) (by norm_num)
      exact div_nonneg hlog2_nn (by linarith)
    have h1 : 0 ≤ Real.log (2 : ℝ) / ((2 : ℝ) ^ (1 / 2 + (5 / 2 : ℝ)) - 1) := by
      rw [show (1 / 2 : ℝ) + 5 / 2 = (3 : ℕ) by norm_num, Real.rpow_natCast]
      exact div_nonneg hlog2_nn (by norm_num)
    have h2 : 0 ≤ Real.log (2 : ℝ) / ((2 : ℝ) ^ (1 / 2 + (15 / 2 : ℝ)) - 1) := by
      rw [show (1 / 2 : ℝ) + 15 / 2 = (8 : ℕ) by norm_num, Real.rpow_natCast]
      exact div_nonneg hlog2_nn (by norm_num)
    have h3 : 0 ≤ Real.log (2 : ℝ) / ((2 : ℝ) ^ (1 / 2 + (99 / 2 : ℝ)) - 1) := by
      rw [show (1 / 2 : ℝ) + 99 / 2 = (50 : ℕ) by norm_num, Real.rpow_natCast]
      have h50 : (2 : ℝ) ^ 50 ≥ 2 := by norm_num
      exact div_nonneg hlog2_nn (by linarith)
    linarith only [h0, h1, h2, h3]
  -- Combine weighted sum over the 4 poles!
  have hH_split :
      ∑ χ : DirichletCharacter ℂ d,
        (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
         ∑ s ∈ Z χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction s : ℝ) * H_poles |s.im|) =
      (1227 / 1000 : ℝ) * (∑ χ : DirichletCharacter ℂ d,
        (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
         ∑ s ∈ Z χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction s : ℝ) * ((3 / 4 : ℝ) / ((3 / 4 : ℝ) ^ 2 + |s.im| ^ 2)))) +
      (573 / 1000 : ℝ) * (∑ χ : DirichletCharacter ℂ d,
        (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
         ∑ s ∈ Z χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction s : ℝ) * ((5 / 2 : ℝ) / ((5 / 2 : ℝ) ^ 2 + |s.im| ^ 2)))) +
      (937 / 1000 : ℝ) * (∑ χ : DirichletCharacter ℂ d,
        (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
         ∑ s ∈ Z χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction s : ℝ) * ((15 / 2 : ℝ) / ((15 / 2 : ℝ) ^ 2 + |s.im| ^ 2)))) +
      (1747 / 1000 : ℝ) * (∑ χ : DirichletCharacter ℂ d,
        (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
         ∑ s ∈ Z χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction s : ℝ) * ((99 / 2 : ℝ) / ((99 / 2 : ℝ) ^ 2 + |s.im| ^ 2)))) := by
    simp only [H_poles, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun χ _ => ?_
    refine Finset.sum_congr rfl fun s _ => by ring
  have hφ_nn : (0 : ℝ) ≤ (d.totient : ℝ) := Nat.cast_nonneg _
  have hd_mul0 := mul_le_mul_of_nonneg_left hdig0 hφ_nn
  have hd_mul1 := mul_le_mul_of_nonneg_left hdig1 hφ_nn
  have hd_mul2 := mul_le_mul_of_nonneg_left hdig2 hφ_nn
  have hd_mul3 := mul_le_mul_of_nonneg_left hdig3 hφ_nn
  rw [hH_split]
  linarith only [hp0, hp1, hp2, hp3, hd_mul0, hd_mul1, hd_mul2, hd_mul3, hprime_comb]

private lemma sum_zeros_all_hadamard (hGRH : GRHHyp) {d : ℕ} [NeZero d]
    (hd3 : 3 ≤ d) (hd2pow : d = 4 ∨ d = 8 ∨ d = 16 ∨ d = 32 ∨ d = 64) (hd100 : d ≤ 100) {δ T : ℝ}
    (hδ0 : 0 < δ) (hδ12 : δ ≤ 1 / 2) (hU_ge : 10000 ≤ 2 / δ)
    (hT12 : (10 ^ 12 : ℝ) ≤ T) (hUT : 7 / 5 * (2 / δ) ≤ T)
    (Zf : DirichletCharacter ℂ d → Finset ℂ)
    (hZf : ∀ χ : DirichletCharacter ℂ d, ∀ z : ℂ,
      z ∈ Zf χ ↔ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ T ∧
        (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
         χ.primitiveCharacter.LFunction z = 0)) :
    let φ : ℝ := (d.totient : ℝ)
    let L : ℝ := Real.log (2 / δ)
    let avgQ : ℝ := (∑ f ∈ d.divisors, (phiPrimInt f : ℝ) * Real.log (f : ℝ)) / φ
    ∑ χ : DirichletCharacter ℂ d,
      (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
       ∑ z ∈ Zf χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖) ≤
      (1 + δ ^ 2 / 8) * (φ * ((1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * avgQ * L - 0.4865 * L +
        0.6280 * avgQ - 0.7286 + 6.688676 / φ + primePoleSum d / φ)) := by
  classical
  intro φ L avgQ
  set U : ℝ := 2 / δ
  have hφ0 : 0 < φ := by dsimp [φ]; exact_mod_cast (by have := totient_ge_two_of_three_le hd3; omega : 0 < d.totient)
  have hlogpi_lo : (1.144703 : ℝ) ≤ Real.log Real.pi := by
    have h1 : (3141592 / 1000000 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d6]
    have h2 : Real.log (3141592 / 1000000 : ℝ) ≤ Real.log Real.pi := Real.log_le_log (by norm_num) h1
    rw [Real.log_div (by norm_num) (by norm_num)] at h2
    have ha := (logLo_le_log_le_logHi (n := 3141592) (by norm_num)).1
    have hb := (logLo_le_log_le_logHi (n := 1000000) (by norm_num)).2
    have ha' : 14960233 ≤ logLo 3141592 := by decide +kernel
    have hb' : logHi 1000000 ≤ 13815530 := by decide +kernel
    have haR : (14960233 : ℝ) ≤ (logLo 3141592 : ℝ) := by exact_mod_cast ha'
    have hbR : (logHi 1000000 : ℝ) ≤ 13815530 := by exact_mod_cast hb'
    push_cast at ha hb; linarith only [h2, ha, hb, haR, hbR]
  set Z_core : ℝ :=
    (1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * avgQ * L - 0.4865 * L + 0.6280 * avgQ -
      0.7286 + 6.688676 / φ + primePoleSum d / φ
  have hper_split : ∀ χ : DirichletCharacter ℂ d,
      (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
       ∑ z ∈ Zf χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖) ≤
      (1 + δ ^ 2 / 8) *
        ((letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
          ∑ z ∈ Zf χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * H_poles |z.im|) -
         (0.4210 * Real.log (χ.conductor : ℝ) + 1.0260) +
         ((1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * Real.log (χ.conductor : ℝ) * L -
           0.4865 * L - 1.1930 * Real.log (χ.conductor : ℝ) - 0.0760)) := by
    intro χ
    have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    let χq := χ.primitiveCharacter
    have hχq : χq.IsPrimitive := χ.primitiveCharacter_isPrimitive
    have hZm := hZf χ
    rw [← Finset.sum_filter_add_sum_filter_not (Zf χ) (fun z => |z.im| ≤ 60)]
    have hflt_gt : (Zf χ).filter (fun z => ¬ |z.im| ≤ 60) = (Zf χ).filter (fun z => 60 < |z.im|) := by
      ext z; simp [not_le]
    rw [hflt_gt]
    have hlow_part :
        ∑ z ∈ (Zf χ).filter (fun z => |z.im| ≤ 60),
          (analyticOrderNatAt χq.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖ ≤
        (1 + δ ^ 2 / 8) *
          ∑ z ∈ (Zf χ).filter (fun z => |z.im| ≤ 60),
            (analyticOrderNatAt χq.LFunction z : ℝ) * H_poles |z.im| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z hz => ?_
      have hzZ := (Finset.mem_filter.mp hz).1
      have hz60 := (Finset.mem_filter.mp hz).2
      rcases (hZm z).mp hzZ with ⟨h0, h1, _, hzero⟩
      have hre := zero_re_eq_half hGRH χq hχq h0 h1 hzero
      have hm1 := (mellinKernel_bound_half hδ0 hδ12 hre).1
      have hnorm_eq : ‖z‖ = Real.sqrt (1 / 4 + |z.im| ^ 2) := by
        rw [Complex.norm_def, Complex.normSq_apply, hre, sq_abs]; ring_nf
      have hgrid := grid_majorant_ok (abs_nonneg z.im) hz60
      have hinv : 1 / ‖z‖ ≤ H_poles |z.im| := by rw [hnorm_eq]; exact hgrid
      have hm_le : ‖mellinKernel δ z‖ ≤ 1 + δ ^ 2 / 8 := by linarith only [hm1, sq_nonneg δ]
      have h1' : ‖mellinKernel δ z‖ / ‖z‖ ≤ (1 + δ ^ 2 / 8) * H_poles |z.im| := by
        calc ‖mellinKernel δ z‖ / ‖z‖ = ‖mellinKernel δ z‖ * (1 / ‖z‖) := by ring
          _ ≤ (1 + δ ^ 2 / 8) * H_poles |z.im| := mul_le_mul hm_le hinv (by positivity) (by positivity)
      have hmul := mul_le_mul_of_nonneg_left h1' (Nat.cast_nonneg (α := ℝ) (analyticOrderNatAt χq.LFunction z))
      linarith only [hmul, show (analyticOrderNatAt χq.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖ =
          (analyticOrderNatAt χq.LFunction z : ℝ) * (‖mellinKernel δ z‖ / ‖z‖) by ring]
    have hhi_part :
        ∑ z ∈ (Zf χ).filter (fun z => 60 < |z.im|),
          (analyticOrderNatAt χq.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖ ≤
        (1 + δ ^ 2 / 8) *
          ∑ z ∈ (Zf χ).filter (fun z => 60 < |z.im|),
            (analyticOrderNatAt χq.LFunction z : ℝ) *
              (if |z.im| ≤ 7 / 5 * U then
                (1 - 0.332 * (|z.im| / U) ^ 2 + (2 / 45 : ℝ) * (|z.im| / U) ^ 4) / |z.im|
               else U ^ 2 / |z.im| ^ 3) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z hz => ?_
      have hzZ := (Finset.mem_filter.mp hz).1
      have hz60 := (Finset.mem_filter.mp hz).2
      rcases (hZm z).mp hzZ with ⟨h0, h1, _, hzero⟩
      have hre := zero_re_eq_half hGRH χq hχq h0 h1 hzero
      have him0 : 0 < |z.im| := by linarith only [hz60]
      have hnorm_ge : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
      have hinv : 1 / ‖z‖ ≤ 1 / |z.im| := one_div_le_one_div_of_le him0 hnorm_ge
      have hbound : ‖mellinKernel δ z‖ / ‖z‖ ≤ (1 + δ ^ 2 / 8) *
          (if |z.im| ≤ 7 / 5 * U then
            (1 - 0.332 * (|z.im| / U) ^ 2 + (2 / 45 : ℝ) * (|z.im| / U) ^ 4) / |z.im|
           else U ^ 2 / |z.im| ^ 3) := by
        split_ifs with hleU
        · have hmD := mellinKernel_bound_optionD hδ0 hδ12 hre hz60.le hleU
          have hpoly_nn : 0 ≤ 1 - 0.332 * (|z.im| / U) ^ 2 + (2 / 45 : ℝ) * (|z.im| / U) ^ 4 := by
            have hu_nn : 0 ≤ |z.im| / U := div_nonneg him0.le (by linarith only [hU_ge])
            have hu14 : |z.im| / U ≤ 7 / 5 := by rw [div_le_iff₀ (by linarith only [hU_ge])]; exact hleU
            have hu2 : (|z.im| / U) ^ 2 ≤ 49 / 25 := by nlinarith only [hu_nn, hu14]
            nlinarith only [hu2, pow_nonneg hu_nn 4]
          have hmD' : ‖mellinKernel δ z‖ ≤ (1 + δ ^ 2 / 8) *
              (1 - 0.332 * (|z.im| / U) ^ 2 + (2 / 45 : ℝ) * (|z.im| / U) ^ 4) :=
            hmD.trans (mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg δ]) hpoly_nn)
          calc ‖mellinKernel δ z‖ / ‖z‖ = ‖mellinKernel δ z‖ * (1 / ‖z‖) := by ring
            _ ≤ ((1 + δ ^ 2 / 8) * (1 - 0.332 * (|z.im| / U) ^ 2 + (2 / 45 : ℝ) * (|z.im| / U) ^ 4)) * (1 / |z.im|) :=
                mul_le_mul hmD' hinv (by positivity) (by positivity)
            _ = (1 + δ ^ 2 / 8) * ((1 - 0.332 * (|z.im| / U) ^ 2 + (2 / 45 : ℝ) * (|z.im| / U) ^ 4) / |z.im|) := by ring
        · have hm2 := (mellinKernel_bound_half hδ0 hδ12 hre).2 him0
          have hU2 : 4 / δ ^ 2 = U ^ 2 := by dsimp [U]; ring
          have hm2' : ‖mellinKernel δ z‖ ≤ (1 + δ ^ 2 / 8) * U ^ 2 / |z.im| ^ 2 := by
            have h1 : 4 * (1 + δ ^ 2 / 8) / (δ ^ 2 * ‖z‖ ^ 2) = (1 + δ ^ 2 / 8) * U ^ 2 / ‖z‖ ^ 2 := by
              rw [← hU2]; ring
            rw [h1] at hm2
            exact hm2.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith only [him0, hnorm_ge]))
          calc ‖mellinKernel δ z‖ / ‖z‖ = ‖mellinKernel δ z‖ * (1 / ‖z‖) := by ring
            _ ≤ ((1 + δ ^ 2 / 8) * U ^ 2 / |z.im| ^ 2) * (1 / |z.im|) :=
                mul_le_mul hm2' hinv (by positivity) (by positivity)
            _ = (1 + δ ^ 2 / 8) * (U ^ 2 / |z.im| ^ 3) := by ring
      have hmul := mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg (α := ℝ) (analyticOrderNatAt χq.LFunction z))
      linarith only [hmul, show (analyticOrderNatAt χq.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖ =
          (analyticOrderNatAt χq.LFunction z : ℝ) * (‖mellinKernel δ z‖ / ‖z‖) by ring]
    have hH_split_z :
        ∑ z ∈ (Zf χ).filter (fun z => |z.im| ≤ 60), (analyticOrderNatAt χq.LFunction z : ℝ) * H_poles |z.im| =
        (∑ z ∈ Zf χ, (analyticOrderNatAt χq.LFunction z : ℝ) * H_poles |z.im|) -
        (∑ z ∈ (Zf χ).filter (fun z => 60 < |z.im|), (analyticOrderNatAt χq.LFunction z : ℝ) * H_poles |z.im|) := by
      have := Finset.sum_filter_add_sum_filter_not (Zf χ) (fun z => |z.im| ≤ 60)
        (fun z => (analyticOrderNatAt χq.LFunction z : ℝ) * H_poles |z.im|)
      rw [hflt_gt] at this; linarith only [this]
    have htail_H := tail_H_lower_3line_bound χq hχq hT12 (Zf χ) hZm
    have htail_w := tail_w_upper_optionD_bound χq hχq hU_ge hUT (Zf χ) hZm
    have hc8 : 0 ≤ 1 + δ ^ 2 / 8 := by positivity
    have hsum_in :
        (∑ z ∈ (Zf χ).filter (fun z => |z.im| ≤ 60), (analyticOrderNatAt χq.LFunction z : ℝ) * H_poles |z.im|) +
        (∑ z ∈ (Zf χ).filter (fun z => 60 < |z.im|), (analyticOrderNatAt χq.LFunction z : ℝ) *
          (if |z.im| ≤ 7 / 5 * U then (1 - 0.332 * (|z.im| / U) ^ 2 + (2 / 45 : ℝ) * (|z.im| / U) ^ 4) / |z.im|
           else U ^ 2 / |z.im| ^ 3)) ≤
        (∑ z ∈ Zf χ, (analyticOrderNatAt χq.LFunction z : ℝ) * H_poles |z.im|) -
        (0.4210 * Real.log (χ.conductor : ℝ) + 1.0260) +
        ((1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * Real.log (χ.conductor : ℝ) * L -
          0.4865 * L - 1.1930 * Real.log (χ.conductor : ℝ) - 0.0760) := by
      linarith only [hH_split_z, htail_H, htail_w]
    have hmul := mul_le_mul_of_nonneg_left hsum_in hc8
    linarith only [hlow_part, hhi_part, hmul]
  have hsum_χ := Finset.sum_le_sum fun χ (_ : χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d))) => hper_split χ
  rw [← Finset.mul_sum] at hsum_χ
  have hhad := all_char_hadamard_4pole_bound hGRH hd3 hd2pow hd100 Zf fun χ s hs => by
    have h := (hZf χ s).mp hs
    exact ⟨h.1, h.2.1, h.2.2.2⟩
  have hcard_univ : (Finset.univ : Finset (DirichletCharacter ℂ d)).card = d.totient := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have hQsum : ∑ χ : DirichletCharacter ℂ d, Real.log (χ.conductor : ℝ) = φ * avgQ := by
    rw [(sum_log_conductor_eq (d := d)).1]; dsimp [avgQ]; field_simp [hφ0.ne']
  have hinner :
      ∑ χ : DirichletCharacter ℂ d,
        ((letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
          ∑ z ∈ Zf χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * H_poles |z.im|) -
         (0.4210 * Real.log (χ.conductor : ℝ) + 1.0260) +
         ((1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * Real.log (χ.conductor : ℝ) * L -
           0.4865 * L - 1.1930 * Real.log (χ.conductor : ℝ) - 0.0760)) ≤ φ * Z_core := by
    have hrearr :
        ∑ χ : DirichletCharacter ℂ d,
          ((letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
            ∑ z ∈ Zf χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * H_poles |z.im|) -
           (0.4210 * Real.log (χ.conductor : ℝ) + 1.0260) +
           ((1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * Real.log (χ.conductor : ℝ) * L -
             0.4865 * L - 1.1930 * Real.log (χ.conductor : ℝ) - 0.0760)) =
        (∑ χ : DirichletCharacter ℂ d,
          (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
           ∑ z ∈ Zf χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * H_poles |z.im|)) +
        ((1 / Real.pi) * L - 1.6140) * (∑ χ : DirichletCharacter ℂ d, Real.log (χ.conductor : ℝ)) +
        φ * ((1 / (2 * Real.pi)) * L ^ 2 - 0.4865 * L - 1.1020) := by
      have h1 : ∀ χ : DirichletCharacter ℂ d,
          ((letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
            ∑ z ∈ Zf χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * H_poles |z.im|) -
           (0.4210 * Real.log (χ.conductor : ℝ) + 1.0260) +
           ((1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * Real.log (χ.conductor : ℝ) * L -
             0.4865 * L - 1.1930 * Real.log (χ.conductor : ℝ) - 0.0760)) =
          (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
           ∑ z ∈ Zf χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * H_poles |z.im|) +
          ((1 / Real.pi) * L - 1.6140) * Real.log (χ.conductor : ℝ) +
          ((1 / (2 * Real.pi)) * L ^ 2 - 0.4865 * L - 1.1020) := fun χ => by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hcard_univ, nsmul_eq_mul]
      rfl
    rw [hrearr, hQsum]
    have hhad' :
        (∑ χ : DirichletCharacter ℂ d,
          (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
           ∑ z ∈ Zf χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * H_poles |z.im|)) ≤
        2.242 * (φ * avgQ - φ * Real.log Real.pi) + φ * 2.93973 + 6.688676 + primePoleSum d := by
      have hcond_eq : ∑ f ∈ d.divisors, (phiPrimInt f : ℝ) * Real.log (f : ℝ) = φ * avgQ := by
        dsimp [avgQ]; field_simp [hφ0.ne']
      rw [hcond_eq] at hhad
      norm_num at hhad ⊢
      exact hhad
    have hbase_le : φ * (2.93973 - 2.242 * Real.log Real.pi - 1.1020) ≤ φ * (-0.7286) := by
      refine mul_le_mul_of_nonneg_left ?_ hφ0.le
      linarith only [hlogpi_lo]
    have hZ_alg : φ * Z_core =
        φ * ((1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * avgQ * L - 0.4865 * L + 0.6280 * avgQ - 0.7286) +
        6.688676 + primePoleSum d := by
      dsimp [Z_core]; field_simp [hφ0.ne']
    linarith only [hhad', hbase_le, hZ_alg]
  exact hsum_χ.trans (mul_le_mul_of_nonneg_left hinner (by positivity))

private lemma smoothed_char_all_hadamard (hGRH : GRHHyp) {d : ℕ} [NeZero d]
    (hd3 : 3 ≤ d) (hd100 : d ≤ 100) (hpf2 : d.primeFactors.card ≤ 2)
    {x y δ T : ℝ} (hx : (10 ^ 13 : ℝ) ≤ x)
    (hδ_eq : δ = 4 * (d.totient : ℝ) / Real.sqrt x) (hT_eq : T = x ^ 2)
    (hyl : x * Real.exp (-δ) ≤ y) (hyh : y ≤ x * Real.exp δ)
    (χ : DirichletCharacter ℂ d) :
    ∃ Z : Finset ℂ,
      (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
       (∀ z, z ∈ Z ↔ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ T ∧ χ.primitiveCharacter.LFunction z = 0) ∧
       ‖(∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
           ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)) -
         (if χ = 1 then ((y * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 : ℝ) : ℂ) else 0)‖ ≤
         Real.sqrt y * (∑ z ∈ Z, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖) +
         (50.15 + 7 * Real.log x)) := by
  classical
  set φ : ℝ := (d.totient : ℝ)
  have hx0 : 0 < x := by linarith only [hx]
  have hsx_ge : (3162277 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by norm_num; linarith only [hx])
  have hsx_pos : 0 < Real.sqrt x := by linarith only [hsx_ge]
  have hφ2 : (2 : ℝ) ≤ φ := by dsimp [φ]; exact_mod_cast totient_ge_two_of_three_le hd3
  have hφ100 : φ ≤ 100 := by
    dsimp [φ]; exact_mod_cast (Nat.totient_le d).trans hd100
  have hφ0 : 0 < φ := by linarith only [hφ2]
  have hδ0 : 0 < δ := by rw [hδ_eq]; positivity
  have hδ_le : δ ≤ 1 / 100 := by
    rw [hδ_eq, div_le_iff₀ hsx_pos]; nlinarith only [hφ100, hsx_ge]
  have hδ12 : δ ≤ 1 / 2 := by linarith only [hδ_le]
  have hT12 : (10 ^ 12 : ℝ) ≤ T := by rw [hT_eq]; nlinarith only [hx]
  have hT2 : 2 ≤ T := by linarith only [hT12]
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hyl
  have hy2 : 2 ≤ y := by
    have he : 1 - δ ≤ Real.exp (-δ) := by linarith only [Real.add_one_le_exp (-δ)]
    nlinarith only [he, hyl, hx, hδ_le]
  have hsy_le : Real.sqrt y ≤ Real.sqrt x * Real.exp (δ / 2) := by
    have hsq : Real.sqrt (x * Real.exp δ) = Real.sqrt x * Real.exp (δ / 2) := by
      rw [Real.sqrt_mul hx0.le]
      congr 1
      refine (Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le).mpr ?_
      rw [← Real.exp_add]; ring_nf
    rw [← hsq]; exact Real.sqrt_le_sqrt hyh
  have hlogy_ub : Real.log (Real.exp δ * y) ≤ Real.log x + 2 * δ := by
    have hle : Real.exp δ * y ≤ x * Real.exp (2 * δ) := by
      calc Real.exp δ * y ≤ Real.exp δ * (x * Real.exp δ) := mul_le_mul_of_nonneg_left hyh (Real.exp_pos _).le
        _ = x * (Real.exp δ * Real.exp δ) := by ring
        _ = x * Real.exp (2 * δ) := by rw [← Real.exp_add, two_mul]
    calc Real.log (Real.exp δ * y) ≤ Real.log (x * Real.exp (2 * δ)) := Real.log_le_log (by positivity) hle
      _ = Real.log x + 2 * δ := by rw [Real.log_mul hx0.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hlogy_ub2 : Real.log y + δ - 1 / 8 ≤ Real.log x + 2 * δ := by
    have h1 : Real.log y ≤ Real.log x + δ := by
      calc Real.log y ≤ Real.log (x * Real.exp δ) := Real.log_le_log hy0 hyh
        _ = Real.log x + δ := by rw [Real.log_mul hx0.ne' (Real.exp_pos _).ne', Real.log_exp]
    linarith only [h1, hδ0]
  have hlogd_hi : Real.log (d : ℝ) ≤ 4.61 := by
    have h1 : Real.log (d : ℝ) ≤ Real.log (100 : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < d)) (by exact_mod_cast hd100)
    have h2 := (logLo_le_log_le_logHi (n := 100) (by norm_num)).2
    have h3 : logHi 100 ≤ 4605180 := by decide +kernel
    have h3R : (logHi 100 : ℝ) ≤ 4605180 := by exact_mod_cast h3
    push_cast at h2; linarith only [h1, h2, h3R]
  let M_fn : ℝ := y * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2
  have h_one_explicit : ∀ {m : ℕ} [NeZero m], m = 1 → ∀ (ψ : DirichletCharacter ℂ m),
      ∃ Z : Finset ℂ,
        (∀ z, z ∈ Z ↔ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ T ∧ ψ.LFunction z = 0) ∧
        ‖(∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
            ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * ψ (n : ZMod m)) -
          (M_fn : ℂ) +
          ∑ z ∈ Z, ((analyticOrderNatAt ψ.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z‖ ≤
          32 * Real.sqrt y * Real.exp (δ / 2) * (Real.log T + 6) / (δ ^ 2 * T ^ 2) +
            (50 + 5 * (Real.log y + δ - 1 / 8)) := by
    intro m _ hm ψ
    subst hm
    have hψ : ψ = 1 := by ext z; rw [Subsingleton.elim z 1]; simp
    subst hψ
    exact smoothed_explicit_sharp_one hGRH hy2 hδ0 hδ12 hT2
  set q := χ.conductor
  have : NeZero q := ⟨χ.conductor_ne_zero⟩
  let χq := χ.primitiveCharacter
  have hχq : χq.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have hagree : ∀ n : ℕ, Nat.Coprime n d → χ (n : ZMod d) = χq (n : ZMod q) := fun n hn => by
    dsimp [χq]; simpa using (χ.primitiveCharacter_apply_of_isCoprime hn.isCoprime).symm
  have heuler := smoothed_euler_loss χ χq hagree hy2 hδ0
  have heuler_ub : (d.primeFactors.card : ℝ) * Real.log (Real.exp δ * y) ≤ 2 * (Real.log x + 2 * δ) := by
    have hpfR : (d.primeFactors.card : ℝ) ≤ 2 := by exact_mod_cast hpf2
    have hlog_nn : 0 ≤ Real.log (Real.exp δ * y) := Real.log_nonneg (by
      have : 1 ≤ Real.exp δ := Real.one_le_exp hδ0.le; nlinarith only [this, hy2])
    exact mul_le_mul hpfR hlogy_ub hlog_nn (by norm_num)
  have hgm_small : ∀ q' : ℕ, q' ≤ d →
      32 * Real.sqrt y * Real.exp (δ / 2) * (Real.log ((q' : ℝ) * T) + 6) / (δ ^ 2 * T ^ 2) ≤ 0.01 := by
    intro q' hq'
    have hexp_d : Real.exp δ ≤ 2 := by
      have h1 := exp_sub_one_le_of_nonneg_le_half hδ0.le hδ12
      nlinarith only [h1, hδ0, hδ_le]
    have hsy_exp : Real.sqrt y * Real.exp (δ / 2) ≤ 2 * Real.sqrt x := by
      calc Real.sqrt y * Real.exp (δ / 2) ≤ Real.sqrt x * Real.exp (δ / 2) * Real.exp (δ / 2) :=
            mul_le_mul_of_nonneg_right hsy_le (Real.exp_pos _).le
        _ = Real.sqrt x * Real.exp δ := by rw [mul_assoc, ← Real.exp_add]; ring_nf
        _ ≤ Real.sqrt x * 2 := mul_le_mul_of_nonneg_left hexp_d hsx_pos.le
        _ = 2 * Real.sqrt x := by ring
    have hlog_ub : Real.log ((q' : ℝ) * T) + 6 ≤ x := by
      have hqR : (q' : ℝ) ≤ 100 := by exact_mod_cast (hq'.trans hd100)
      have hlogT : Real.log T ≤ 4 * Real.sqrt x := by
        have hT4 : Real.log T = 4 * Real.log (Real.sqrt x) := by
          rw [hT_eq, ← Real.sq_sqrt hx0.le, show (Real.sqrt x ^ 2) ^ 2 = Real.sqrt x ^ 4 by ring, Real.log_pow]; norm_num
        have h2 := Real.log_le_sub_one_of_pos hsx_pos
        linarith only [hT4, h2]
      have hlogqT : Real.log ((q' : ℝ) * T) ≤ Real.log (100 * T) := by
        rcases eq_or_ne q' 0 with rfl | hqne
        · simp only [Nat.cast_zero, zero_mul, Real.log_zero]; exact Real.log_nonneg (by nlinarith only [hT2])
        · have hqp : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hqne
          exact Real.log_le_log (mul_pos hqp (by positivity)) (mul_le_mul_of_nonneg_right hqR (by positivity))
      have h100T : Real.log (100 * T) = Real.log 100 + Real.log T := Real.log_mul (by norm_num) (by positivity)
      have h100 : Real.log 100 ≤ 100 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 100)]
      have h4sx : 4 * Real.sqrt x + 106 ≤ x := by
        have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
        nlinarith only [hsq, hsx_ge]
      linarith only [hlogT, hlogqT, h100T, h100, h4sx]
    have hden_ge : 64 * x ^ 3 ≤ δ ^ 2 * T ^ 2 := by
      have h1 : δ ^ 2 * T ^ 2 = (4 * φ) ^ 2 * x ^ 3 := by
        rw [hδ_eq, hT_eq, div_pow, Real.sq_sqrt hx0.le]; field_simp [hx0.ne']
      have h64 : (64 : ℝ) ≤ (4 * φ) ^ 2 := by nlinarith only [hφ2]
      rw [h1]; exact mul_le_mul_of_nonneg_right h64 (pow_nonneg hx0.le 3)
    have hnum_le : 32 * Real.sqrt y * Real.exp (δ / 2) * (Real.log ((q' : ℝ) * T) + 6) ≤ 64 * Real.sqrt x * x := by
      have h1 : 32 * (Real.sqrt y * Real.exp (δ / 2)) ≤ 64 * Real.sqrt x := by linarith only [hsy_exp]
      have hlog_nn : 0 ≤ Real.log ((q' : ℝ) * T) + 6 := by
        rcases eq_or_ne q' 0 with rfl | hqne
        · simp
        · have hq1 : (1 : ℝ) ≤ (q' : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hqne
          have hqT1 : (1 : ℝ) ≤ (q' : ℝ) * T := by nlinarith only [hq1, hT2]
          linarith only [Real.log_nonneg hqT1]
      calc 32 * Real.sqrt y * Real.exp (δ / 2) * (Real.log ((q' : ℝ) * T) + 6)
          = (32 * (Real.sqrt y * Real.exp (δ / 2))) * (Real.log ((q' : ℝ) * T) + 6) := by ring
        _ ≤ (64 * Real.sqrt x) * x := mul_le_mul h1 hlog_ub hlog_nn (by positivity)
        _ = 64 * Real.sqrt x * x := by ring
    calc 32 * Real.sqrt y * Real.exp (δ / 2) * (Real.log ((q' : ℝ) * T) + 6) / (δ ^ 2 * T ^ 2)
        ≤ (64 * Real.sqrt x * x) / (64 * x ^ 3) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      _ ≤ 0.01 := by
          rw [div_le_iff₀ (by positivity)]
          have hsx_le_x : Real.sqrt x ≤ x := Real.sqrt_le_iff.mpr ⟨hx0.le, by nlinarith only [hx]⟩
          have hx2_big : (10000 : ℝ) ≤ x ^ 2 := by nlinarith only [hx]
          have hx3 : 64 * Real.sqrt x * x ≤ 64 * x ^ 2 := by nlinarith only [hsx_le_x, hx0]
          nlinarith only [hx3, hx2_big, hx]
  have hZs_norm : ∀ (Z : Finset ℂ),
      (∀ z, z ∈ Z ↔ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ T ∧ χq.LFunction z = 0) →
      ‖∑ z ∈ Z, ((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z‖ ≤
        Real.sqrt y * ∑ z ∈ Z, (analyticOrderNatAt χq.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖ := by
    intro Z hZm
    calc ‖∑ z ∈ Z, ((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z‖
        ≤ ∑ z ∈ Z, ‖((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z‖ :=
          norm_sum_le _ _
      _ = Real.sqrt y * ∑ z ∈ Z, (analyticOrderNatAt χq.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z hz => ?_
          rcases (hZm z).mp hz with ⟨h0, h1, _, hzero⟩
          have hre := zero_re_eq_half hGRH χq hχq h0 h1 hzero
          rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast, norm_cpow_of_re_eq_half hy0 hre]
          ring
  have hnorm3 : ∀ u v w : ℂ, ‖u‖ ≤ ‖u - v‖ + ‖v + w‖ + ‖w‖ := by
    intro u v w
    have h1 : u = (u - v) + (v + w) - w := by ring
    conv_lhs => rw [h1]
    exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  by_cases hχ1 : χ = 1
  · have hq1 : q = 1 := by dsimp [q]; subst hχ1; exact DirichletCharacter.conductor_one
    obtain ⟨Z, hZm, hZb⟩ := h_one_explicit hq1 χq
    refine ⟨Z, hZm, ?_⟩
    rw [ite_eq_left hχ1]
    have hgm1 : 32 * Real.sqrt y * Real.exp (δ / 2) * (Real.log T + 6) / (δ ^ 2 * T ^ 2) ≤ 0.01 := by
      simpa using hgm_small 1 (by omega)
    have hzs := hZs_norm Z hZm
    have htri := hnorm3
      ((∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)) - (M_fn : ℂ))
      ((∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
          ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χq (n : ZMod q)) - (M_fn : ℂ))
      (∑ z ∈ Z, ((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z)
    rw [sub_sub_sub_cancel_right] at htri
    linarith only [htri, heuler, heuler_ub, hZb, hgm1, hlogy_ub2, hzs, hδ_le]
  · have hq2 : 2 ≤ q := two_le_conductor_of_ne_one χ hχ1
    have hqd : q ≤ d := Nat.le_of_dvd (by omega) χ.conductor_dvd_level
    obtain ⟨Z, hZm, hZb⟩ := smoothed_explicit_sharp hGRH hq2 hqd χq hχq hy2 hδ0 hδ12 hT2
    refine ⟨Z, hZm, ?_⟩
    rw [ite_eq_right hχ1, sub_zero]
    have hgm2 := hgm_small q hqd
    have hlow8 : (3 / 2 : ℝ) * (zeroSumPart12 d 8 + zeroSumPart3 d 8) + 0.01 ≤ 50 := by
      have h1 := zeroSum_bound_8 (qmax := d) (by omega)
      linarith only [h1, hlogd_hi]
    have hzs := hZs_norm Z hZm
    have htri := hnorm3
      (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d))
      (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
        ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χq (n : ZMod q))
      (∑ z ∈ Z, ((analyticOrderNatAt χq.LFunction z : ℕ) : ℂ) * (y : ℂ) ^ z * mellinKernel δ z / z)
    linarith only [htri, heuler, heuler_ub, hZb, hgm2, hlow8, hlogy_ub2, hzs, hδ_le]

lemma psiAP_abs_le_of_all_hadamard (hGRH : GRHHyp) {d a : ℕ} [NeZero d]
    (hd3 : 3 ≤ d) (hd2pow : d = 4 ∨ d = 8 ∨ d = 16 ∨ d = 32 ∨ d = 64) (hd100 : d ≤ 100) (hpf2 : d.primeFactors.card ≤ 2)
    (ha : Nat.Coprime a d) {x : ℝ} (hx : (10 ^ 13 : ℝ) ≤ x) :
    let φ : ℝ := (d.totient : ℝ)
    let δ : ℝ := 4 * φ / Real.sqrt x
    let L : ℝ := Real.log (2 / δ)
    let avgQ : ℝ := (∑ f ∈ d.divisors, (phiPrimInt f : ℝ) * Real.log (f : ℝ)) / φ
    |psiAP x d a - x / φ| ≤
      Real.sqrt x * (
        (1 + 0.55 * δ) *
          ((1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * avgQ * L - 0.4865 * L + 0.6280 * avgQ -
           0.7286 + 6.688676 / φ + primePoleSum d / φ) +
        (50.15 + 7 * Real.log x) / Real.sqrt x +
        4 * (1 + 1.2 * δ)) := by
  classical
  intro φ δ L avgQ
  have hx0 : 0 < x := by linarith only [hx]
  have hx2 : 2 ≤ x := by linarith only [hx]
  have hsx_ge : (3162277 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by norm_num; linarith only [hx])
  have hsx_pos : 0 < Real.sqrt x := by linarith only [hsx_ge]
  have hφ2 : (2 : ℝ) ≤ φ := by dsimp [φ]; exact_mod_cast totient_ge_two_of_three_le hd3
  have hφ100 : φ ≤ 100 := by
    dsimp [φ]; exact_mod_cast (Nat.totient_le d).trans hd100
  have hφ0 : 0 < φ := by linarith only [hφ2]
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ_le : δ ≤ 1 / 100 := by
    dsimp [δ]; rw [div_le_iff₀ hsx_pos]; nlinarith only [hφ100, hsx_ge]
  have hδ12 : δ ≤ 1 / 2 := by linarith only [hδ_le]
  set U : ℝ := 2 / δ
  have hU_ge : 10000 ≤ U := by
    dsimp [U, δ]
    rw [le_div_iff₀ (by positivity)]
    have h1 : 4 * φ / Real.sqrt x ≤ 400 / 3162277 := by
      calc 4 * φ / Real.sqrt x ≤ 400 / Real.sqrt x := by gcongr; linarith only [hφ100]
        _ ≤ 400 / 3162277 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsx_ge
    linarith only [h1]
  set T : ℝ := x ^ 2
  have hT12 : (10 ^ 12 : ℝ) ≤ T := by dsimp [T]; nlinarith only [hx]
  have hUT : 7 / 5 * U ≤ T := by
    have hU_le_sx : U ≤ Real.sqrt x := by
      dsimp [U, δ]; rw [div_div_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith only [hφ2, hsx_pos]
    have hsx_le_x : Real.sqrt x ≤ x := Real.sqrt_le_iff.mpr ⟨hx0.le, by nlinarith only [hx]⟩
    dsimp [T]; nlinarith only [hU_le_sx, hsx_le_x, hx]
  set Z_core : ℝ :=
    (1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * avgQ * L - 0.4865 * L + 0.6280 * avgQ -
      0.7286 + 6.688676 / φ + primePoleSum d / φ
  let S_ap (y : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
      if Nat.ModEq d n a then ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) else 0
  let M_fn (y : ℝ) : ℝ := y * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2
  have hap_y : ∀ y : ℝ, x * Real.exp (-δ) ≤ y → y ≤ x * Real.exp δ →
      |φ * S_ap y - M_fn y| ≤ φ * Real.sqrt x * ((1 + 0.55 * δ) * Z_core + (50.15 + 7 * Real.log x) / Real.sqrt x) := by
    intro y hyl hyh
    have hsy_le : Real.sqrt y ≤ Real.sqrt x * Real.exp (δ / 2) := by
      have hsq : Real.sqrt (x * Real.exp δ) = Real.sqrt x * Real.exp (δ / 2) := by
        rw [Real.sqrt_mul hx0.le]
        congr 1
        refine (Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le).mpr ?_
        rw [← Real.exp_add]; ring_nf
      rw [← hsq]; exact Real.sqrt_le_sqrt hyh
    have hex_char : ∀ χ : DirichletCharacter ℂ d,
        ∃ Z : Finset ℂ,
          (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
           (∀ z, z ∈ Z ↔ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ T ∧ χ.primitiveCharacter.LFunction z = 0) ∧
           ‖(∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
               ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)) -
             (if χ = 1 then (M_fn y : ℂ) else 0)‖ ≤
             Real.sqrt y * (∑ z ∈ Z, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖) +
             (50.15 + 7 * Real.log x)) := fun χ => by
      obtain ⟨Z, hZ1, hZ2⟩ := smoothed_char_all_hadamard hGRH hd3 hd100 hpf2 hx rfl rfl hyl hyh χ
      refine ⟨Z, hZ1, ?_⟩
      convert hZ2
    choose Zf hZf using hex_char
    have hZ_all_sum := sum_zeros_all_hadamard hGRH hd3 hd2pow hd100 hδ0 hδ12 hU_ge hT12 hUT Zf (fun χ => (hZf χ).1)
    dsimp only at hZ_all_sum
    have hZ_core_nn : 0 ≤ φ * Z_core := by
      have hnn : 0 ≤ ∑ χ : DirichletCharacter ℂ d,
          (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
           ∑ z ∈ Zf χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖) :=
        Finset.sum_nonneg fun χ _ => Finset.sum_nonneg fun z _ => by positivity
      have hle : 0 ≤ (1 + δ ^ 2 / 8) * (φ * Z_core) := hnn.trans hZ_all_sum
      have hc8 : 0 < 1 + δ ^ 2 / 8 := by positivity
      nlinarith only [hle, hc8]
    have hfac_le : Real.sqrt y * (1 + δ ^ 2 / 8) ≤ Real.sqrt x * (1 + 0.55 * δ) := by
      have hexp2 : Real.exp (δ / 2) ≤ 1 + δ / 2 + (δ / 2) ^ 2 := by
        have h1 := exp_sub_one_le_of_nonneg_le_half (u := δ / 2) (by linarith only [hδ0]) (by linarith only [hδ_le])
        linarith only [h1]
      have hprod : Real.exp (δ / 2) * (1 + δ ^ 2 / 8) ≤ 1 + 0.55 * δ := by
        have h1 : Real.exp (δ / 2) * (1 + δ ^ 2 / 8) ≤ (1 + δ / 2 + (δ / 2) ^ 2) * (1 + δ ^ 2 / 8) :=
          mul_le_mul_of_nonneg_right hexp2 (by positivity)
        have hexp_alg : (1 + δ / 2 + (δ / 2) ^ 2) * (1 + δ ^ 2 / 8) =
            1 + δ / 2 + (3 / 8) * δ ^ 2 + (1 / 16) * δ ^ 3 + (1 / 32) * δ ^ 4 := by ring
        have hd2 : δ ^ 2 ≤ δ / 100 := by nlinarith only [hδ0, hδ_le]
        have hd3 : δ ^ 3 ≤ δ / 10000 := by nlinarith only [hδ0, hδ_le, hd2]
        have hd4 : δ ^ 4 ≤ δ / 1000000 := by nlinarith only [hδ0, hδ_le, hd3]
        linarith only [h1, hexp_alg, hd2, hd3, hd4, hδ0]
      calc Real.sqrt y * (1 + δ ^ 2 / 8)
          ≤ (Real.sqrt x * Real.exp (δ / 2)) * (1 + δ ^ 2 / 8) := mul_le_mul_of_nonneg_right hsy_le (by positivity)
        _ = Real.sqrt x * (Real.exp (δ / 2) * (1 + δ ^ 2 / 8)) := by ring
        _ ≤ Real.sqrt x * (1 + 0.55 * δ) := mul_le_mul_of_nonneg_left hprod hsx_pos.le
    have hcard_univ : (Finset.univ : Finset (DirichletCharacter ℂ d)).card = d.totient := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    have horth := smooth_orthogonality (d := d) ha y δ
    have hS_ap_eq : ((φ * S_ap y - M_fn y : ℝ) : ℂ) =
        ∑ χ : DirichletCharacter ℂ d, χ (a : ZMod d)⁻¹ *
          ((∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
              ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)) -
           if χ = 1 then (M_fn y : ℂ) else 0) := by
      have hSapC : ((φ * S_ap y : ℝ) : ℂ) =
          (d.totient : ℂ) * ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
            if Nat.ModEq d n a then
              ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ)
            else 0 := by
        dsimp [φ, S_ap]; push_cast; congr 1
        refine Finset.sum_congr rfl fun n _ => ?_; split_ifs <;> simp
      have ha1 : (1 : DirichletCharacter ℂ d) (a : ZMod d)⁻¹ = 1 := by
        obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime a d).mpr ha
        have hinv : IsUnit (a : ZMod d)⁻¹ := by rw [← hu, ZMod.inv_coe_unit]; exact (u⁻¹).isUnit
        exact MulChar.one_apply hinv
      have hM_sum : ∑ χ : DirichletCharacter ℂ d, χ (a : ZMod d)⁻¹ * (if χ = 1 then (M_fn y : ℂ) else 0) =
          (M_fn y : ℂ) := by
        rw [Finset.sum_eq_single (1 : DirichletCharacter ℂ d)]
        · rw [ha1, one_mul, ite_eq_left rfl]
        · intro χ _ hne; rw [ite_eq_right hne, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [Complex.ofReal_sub, hSapC, horth]
      simp_rw [mul_sub, Finset.sum_sub_distrib, hM_sum]
    have habs_norm : |φ * S_ap y - M_fn y| = ‖((φ * S_ap y - M_fn y : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [habs_norm, hS_ap_eq]
    calc ‖∑ χ : DirichletCharacter ℂ d, χ (a : ZMod d)⁻¹ *
            ((∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
                ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)) -
             if χ = 1 then (M_fn y : ℂ) else 0)‖
        ≤ ∑ χ : DirichletCharacter ℂ d, ‖χ (a : ZMod d)⁻¹ *
            ((∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * y⌋₊,
                ((ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) : ℝ) : ℂ) * χ (n : ZMod d)) -
             if χ = 1 then (M_fn y : ℂ) else 0)‖ := norm_sum_le _ _
      _ ≤ ∑ χ : DirichletCharacter ℂ d,
            (Real.sqrt y * (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
              ∑ z ∈ Zf χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖) +
             (50.15 + 7 * Real.log x)) := by
          refine Finset.sum_le_sum fun χ _ => ?_
          rw [norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one (a : ZMod d)⁻¹)).trans (hZf χ).2
      _ = Real.sqrt y * (∑ χ : DirichletCharacter ℂ d,
            (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
             ∑ z ∈ Zf χ, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) * ‖mellinKernel δ z‖ / ‖z‖)) +
          φ * (50.15 + 7 * Real.log x) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hcard_univ, nsmul_eq_mul]
      _ ≤ Real.sqrt y * ((1 + δ ^ 2 / 8) * (φ * Z_core)) + φ * (50.15 + 7 * Real.log x) := by
          exact add_le_add (mul_le_mul_of_nonneg_left hZ_all_sum (Real.sqrt_nonneg y)) le_rfl
      _ = (Real.sqrt y * (1 + δ ^ 2 / 8)) * (φ * Z_core) + φ * (50.15 + 7 * Real.log x) := by ring
      _ ≤ (Real.sqrt x * (1 + 0.55 * δ)) * (φ * Z_core) + φ * (50.15 + 7 * Real.log x) := by
          exact add_le_add (mul_le_mul_of_nonneg_right hfac_le hZ_core_nn) le_rfl
      _ = φ * Real.sqrt x * ((1 + 0.55 * δ) * Z_core + (50.15 + 7 * Real.log x) / Real.sqrt x) := by
          field_simp [hsx_pos.ne']
  -- Combine upper (y = x exp δ) and lower (y = x exp(-δ)) bounds!
  have hsw := smoothPhi_ap_sandwich hx2 hδ0 d a
  have hsinh_eq : ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 =
      ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / (2 * (δ / 2))) ^ 2 := by ring
  have hsinh_lo : 1 ≤ ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 := by
    rw [hsinh_eq]; exact sinh_div_sq_ge_one (by linarith only [hδ0])
  have hsinh_hi : ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 ≤ 1 + δ ^ 2 / 8 := by
    rw [hsinh_eq]
    have h := sinh_div_sq_le (u := δ / 2) (by linarith only [hδ0]) (by linarith only [hδ_le])
    linarith only [h, show (δ / 2) ^ 2 / 2 = δ ^ 2 / 8 by ring]
  have hxd_eq : x * δ = 4 * φ * Real.sqrt x := by
    dsimp [δ]
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
    rw [mul_div_assoc', div_eq_iff hsx_pos.ne', mul_assoc, hsq]
    ring
  rw [abs_le]
  constructor
  · -- Lower bound: y = x * Real.exp (-δ)
    have hy_lo := hap_y (x * Real.exp (-δ)) le_rfl (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hδ0])) hx0.le)
    have hlow1 := (abs_le.mp hy_lo).1
    have hM_lo : x * (1 - δ) ≤ M_fn (x * Real.exp (-δ)) := by
      dsimp [M_fn]
      have he : 1 - δ ≤ Real.exp (-δ) := by linarith only [Real.add_one_le_exp (-δ)]
      have h1 : x * (1 - δ) ≤ x * Real.exp (-δ) := mul_le_mul_of_nonneg_left he hx0.le
      calc x * (1 - δ) ≤ x * Real.exp (-δ) * 1 := by linarith only [h1]
        _ ≤ x * Real.exp (-δ) * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 :=
            mul_le_mul_of_nonneg_left hsinh_lo (by positivity)
    have hS_le_psi : S_ap (x * Real.exp (-δ)) ≤ psiAP x d a := hsw.1
    have hφS_le : φ * S_ap (x * Real.exp (-δ)) ≤ φ * psiAP x d a := mul_le_mul_of_nonneg_left hS_le_psi hφ0.le
    have hcomb : -(φ * Real.sqrt x * ((1 + 0.55 * δ) * Z_core + (50.15 + 7 * Real.log x) / Real.sqrt x + 4 * (1 + 1.2 * δ))) ≤
        φ * psiAP x d a - x := by
      have h4_le : x * δ ≤ φ * Real.sqrt x * (4 * (1 + 1.2 * δ)) := by
        rw [hxd_eq]
        have hpos : 0 < φ * Real.sqrt x := mul_pos hφ0 hsx_pos
        nlinarith only [hpos, hδ0]
      linarith only [hlow1, hM_lo, hφS_le, h4_le]
    have hdiv := div_le_div_of_nonneg_right hcomb hφ0.le
    have hlhs : -(φ * Real.sqrt x * ((1 + 0.55 * δ) * Z_core + (50.15 + 7 * Real.log x) / Real.sqrt x + 4 * (1 + 1.2 * δ))) / φ =
        -(Real.sqrt x * ((1 + 0.55 * δ) * Z_core + (50.15 + 7 * Real.log x) / Real.sqrt x + 4 * (1 + 1.2 * δ))) := by
      field_simp [hφ0.ne']
    have hrhs : (φ * psiAP x d a - x) / φ = psiAP x d a - x / φ := by field_simp [hφ0.ne']
    linarith only [hdiv, hlhs, hrhs]
  · -- Upper bound: y = x * Real.exp δ
    have hy_hi := hap_y (x * Real.exp δ) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hx0.le) le_rfl
    have hhi1 := (abs_le.mp hy_hi).2
    have hM_hi : M_fn (x * Real.exp δ) ≤ x + x * δ * (1 + 1.2 * δ) := by
      dsimp [M_fn]
      have he : Real.exp δ ≤ 1 + δ + δ ^ 2 := by
        have := exp_sub_one_le_of_nonneg_le_half hδ0.le hδ12; linarith
      have h1 : Real.exp δ * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 ≤
          (1 + δ + δ ^ 2) * (1 + δ ^ 2 / 8) :=
        mul_le_mul he hsinh_hi (by positivity) (by positivity)
      have h2 : (1 + δ + δ ^ 2) * (1 + δ ^ 2 / 8) ≤ 1 + δ * (1 + 1.2 * δ) := by
        have hd3 : δ ^ 3 ≤ δ ^ 2 / 100 := by nlinarith only [hδ0, hδ_le]
        have hd4 : δ ^ 4 ≤ δ ^ 2 / 10000 := by nlinarith only [hδ0, hδ_le, hd3]
        linarith only [hd3, hd4, sq_nonneg δ, show (1 + δ + δ ^ 2) * (1 + δ ^ 2 / 8) =
            1 + δ + (9 / 8) * δ ^ 2 + (1 / 8) * δ ^ 3 + (1 / 8) * δ ^ 4 by ring]
      have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) hx0.le
      linarith only [h3, show x * (Real.exp δ * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2) =
          x * Real.exp δ * ((Real.exp (δ / 2) - Real.exp (-(δ / 2))) / δ) ^ 2 by ring]
    have hpsi_le_S : psiAP x d a ≤ S_ap (x * Real.exp δ) := hsw.2
    have hφpsi_le : φ * psiAP x d a ≤ φ * S_ap (x * Real.exp δ) := mul_le_mul_of_nonneg_left hpsi_le_S hφ0.le
    have hcomb : φ * psiAP x d a - x ≤
        φ * Real.sqrt x * ((1 + 0.55 * δ) * Z_core + (50.15 + 7 * Real.log x) / Real.sqrt x + 4 * (1 + 1.2 * δ)) := by
      have h4_eq : x * δ * (1 + 1.2 * δ) = φ * Real.sqrt x * (4 * (1 + 1.2 * δ)) := by rw [hxd_eq]; ring
      linarith only [hhi1, hM_hi, hφpsi_le, h4_eq]
    have hdiv := div_le_div_of_nonneg_right hcomb hφ0.le
    have hlhs : (φ * psiAP x d a - x) / φ = psiAP x d a - x / φ := by field_simp [hφ0.ne']
    have hrhs : (φ * Real.sqrt x * ((1 + 0.55 * δ) * Z_core + (50.15 + 7 * Real.log x) / Real.sqrt x + 4 * (1 + 1.2 * δ))) / φ =
        Real.sqrt x * ((1 + 0.55 * δ) * Z_core + (50.15 + 7 * Real.log x) / Real.sqrt x + 4 * (1 + 1.2 * δ)) := by
      field_simp [hφ0.ne']
    linarith only [hdiv, hlhs, hrhs]

-- Computable Möbius, primitive character count, and 8-slab verifier
private def muStep : ℕ → ℕ → ℕ → ℤ → ℤ
  | 0, _, n, acc => if 1 < n then -acc else acc
  | fuel + 1, p, n, acc =>
    if n < p * p then (if 1 < n then -acc else acc)
    else if n % p = 0 then
      let m := n / p
      if m % p = 0 then 0 else muStep fuel (p + 1) m (-acc)
    else muStep fuel (p + 1) n acc

private def muComp (n : ℕ) : ℤ :=
  if n = 0 then 0 else if n = 1 then 1 else muStep 12 2 n 1

def phiPrimComp (f : ℕ) : ℤ :=
  ∑ k ∈ f.divisors, muComp (f / k) * (k.totient : ℤ)

private lemma phiPrimComp_divisor_sum :
    ∀ m ∈ Finset.Icc 1 100, ∑ f ∈ m.divisors, phiPrimComp f = (m.totient : ℤ) := by decide +kernel

lemma phiPrimComp_eq : ∀ f : ℕ, 1 ≤ f → f ≤ 100 → phiPrimComp f = phiPrimInt f := by
  intro f
  induction f using Nat.strong_induction_on with
  | ind m ih =>
    intro hm1 hm100
    have : NeZero m := ⟨by omega⟩
    have h1 : ∑ g ∈ m.divisors, phiPrimComp g = (m.totient : ℤ) :=
      phiPrimComp_divisor_sum m (Finset.mem_Icc.mpr ⟨hm1, hm100⟩)
    have h2 : ∑ g ∈ m.divisors, phiPrimInt g = (m.totient : ℤ) := (sum_log_conductor_eq (d := m)).2
    have hm_mem : m ∈ m.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
    have hsplit1 := (Finset.add_sum_erase m.divisors phiPrimComp hm_mem).symm
    have hsplit2 := (Finset.add_sum_erase m.divisors phiPrimInt hm_mem).symm
    have herase : ∑ g ∈ m.divisors.erase m, phiPrimComp g = ∑ g ∈ m.divisors.erase m, phiPrimInt g := by
      refine Finset.sum_congr rfl fun g hg => ?_
      have hg_ne : g ≠ m := (Finset.mem_erase.mp hg).1
      have hg_dvd : g ∣ m := Nat.dvd_of_mem_divisors (Finset.mem_erase.mp hg).2
      have hg_pos : 0 < g := Nat.pos_of_mem_divisors (Finset.mem_erase.mp hg).2
      have hg_le : g ≤ m := Nat.le_of_dvd (by omega) hg_dvd
      exact ih g (by omega) (by omega) (by omega)
    linarith only [h1, h2, hsplit1, hsplit2, herase]


def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

private def pow2ListSum (d : ℕ) : ℤ :=
  (([1, 2, 4, 8, 16, 32, 64].filter (fun f => decide (f ∣ d))).map fun f =>
    if 0 ≤ phiPrimComp f then phiPrimComp f * (logHi f : ℤ) else phiPrimComp f * (logLo f : ℤ)).sum

def avgQHi1e6 (d : ℕ) : ℕ :=
  let ph := d.totient
  let num : ℤ := ∑ f ∈ d.divisors,
    if 0 ≤ phiPrimComp f then phiPrimComp f * (logHi f : ℤ) else phiPrimComp f * (logLo f : ℤ)
  ceilDiv num.toNat ph

def avgQHi1e6Fast (d : ℕ) : ℕ := ceilDiv (pow2ListSum d).toNat (d / 2)

lemma pow2_totient_eq {d : ℕ} (hd : d = 4 ∨ d = 8 ∨ d = 16 ∨ d = 32 ∨ d = 64) :
    d.totient = d / 2 := by
  have hpow : ∃ k, 2 ≤ k ∧ d = 2 ^ k := by
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨4, by decide, by decide⟩
    · exact ⟨5, by decide, by decide⟩
    · exact ⟨6, by decide, by decide⟩
  rcases hpow with ⟨k, hk, rfl⟩
  rw [Nat.totient_prime_pow (by decide : Nat.Prime 2) (by omega), Nat.sub_one]
  cases k with
  | zero => omega
  | succ m => simp [pow_succ]

lemma pow2_primeFactors_card {d : ℕ} (hd : d = 4 ∨ d = 8 ∨ d = 16 ∨ d = 32 ∨ d = 64) :
    d.primeFactors.card ≤ 2 := by
  have hpow : ∃ k, 2 ≤ k ∧ d = 2 ^ k := by
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨4, by decide, by decide⟩
    · exact ⟨5, by decide, by decide⟩
    · exact ⟨6, by decide, by decide⟩
  rcases hpow with ⟨k, hk, rfl⟩
  rw [Nat.primeFactors_prime_pow (by omega) (by decide : Nat.Prime 2)]
  simp

lemma pow2_divSum_eq {d : ℕ} (hd : d = 4 ∨ d = 8 ∨ d = 16 ∨ d = 32 ∨ d = 64) :
    (∑ f ∈ d.divisors, if 0 ≤ phiPrimComp f then phiPrimComp f * (logHi f : ℤ) else phiPrimComp f * (logLo f : ℤ)) =
      pow2ListSum d := by
  have hpow : ∃ k, k ∈ [2, 3, 4, 5, 6] ∧ d = 2 ^ k := by
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact ⟨2, by simp, by decide⟩
    · exact ⟨3, by simp, by decide⟩
    · exact ⟨4, by simp, by decide⟩
    · exact ⟨5, by simp, by decide⟩
    · exact ⟨6, by simp, by decide⟩
  rcases hpow with ⟨k, hk, rfl⟩
  rw [Nat.divisors_prime_pow (by decide : Nat.Prime 2), Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    decide +kernel

def sixthLo (n : ℕ) : ℕ :=
  if 13867245015625 ≤ n then 155
  else if 12332795428864 ≤ n then 152
  else if 11852352208961 ≤ n then 151
  else 100

def tenthCubeLo (n : ℕ) : ℕ :=
  if 11000000000000 ≤ n then 8177
  else 3981

def checkSlabD (xl xr d : ℕ) : Bool :=
  let ph := d / 2
  let c := 4 * ph
  let sx_lo := Nat.sqrt xl
  let sx_hi := isqrtHi xr
  let target := (sx_lo * 10 ^ 12) / (3360 * logHi xl)
  let Q := avgQHi1e6Fast d
  let L_hi := logHi (2 * sx_hi) - logLo c
  let t_quad := ceilDiv (159156 * L_hi * L_hi + 318311 * Q * L_hi) (10 ^ 12)
  let t_linQ := ceilDiv (628000 * Q) (10 ^ 6)
  let t_pole := ceilDiv 6688676 ph
  let t_linL := (486500 * L_hi) / (10 ^ 6)
  let Z_core := t_quad + t_linQ + t_pole - t_linL - 728600
  let Z_tot := Z_core + ceilDiv (55 * c * Z_core) (100 * sx_lo)
  let extra := ceilDiv (50150000 + 7 * logHi xr) sx_lo
  let smooth := 4000000 + ceilDiv (4800000 * c) sx_lo
  let s6 := sixthLo xl
  let s4 := Nat.sqrt sx_lo
  let s10 := tenthCubeLo xl
  let theta_sub := 2394296 + ceilDiv (2 * logHi xr + 1040000) s6 + ceilDiv 1400000 s4 + ceilDiv (2 * logHi xr) s10
  decide (0 ≤ pow2ListSum d) &&
  decide (logLo c ≤ logHi (2 * sx_hi)) &&
  decide (t_linL + 728600 ≤ t_quad + t_linQ + t_pole) &&
  decide (0 < s6) && decide (s6 ^ 6 ≤ xl) &&
  decide (0 < s4) && decide (s4 ^ 4 ≤ xl) &&
  decide (0 < s10) && decide (s10 ^ 10 ≤ xl ^ 3) &&
  decide (Z_tot + extra + smooth + theta_sub ≤ target)


end Conjectures.Cuts.Task526cAnalytic
end
