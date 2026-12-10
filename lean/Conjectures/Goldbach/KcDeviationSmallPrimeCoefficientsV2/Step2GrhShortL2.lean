import Mathlib
import Conjectures.Goldbach.KcDeviationSmallPrimeCoefficientsV2.Step2GrhShortL2B

/-!
# Step 2: GRH Short-Interval Wheel `L^2` Bound

Proves `step2_grh_wheel_l2`: under GRH, for `0 < A, B`, `Odd A`, `Odd B`, `Nat.Coprime A B`,
`2 ≤ z`, `3 ≤ N`, `(log 3N)^2 ≤ h / B`, `A * h ≤ √N`, `(VMod z B)^2 ≤ h / B`,
and any subinterval `I ⊆ [0, h]`:
`∑ n ∈ NSset N A B, (Rw sgn A B ⌊h⌋ (1_I * wheelWeight z B) n - ((hi - lo) / B) * uAB A B * Sq (VAB z A B) n)^2`
`  ≤ C * (VMod z B)^6 * uAB A B * N * (h / B) * (log 3N)^2`.
-/

namespace KcDeviationSpcV2

open scoped BigOperators
open Finset Complex Real MeasureTheory KcDev.SingularWheel

noncomputable section

private lemma log_three_N_ge_two {N : ℝ} (hN : 3 ≤ N) : 2 ≤ Real.log (3 * N) := by
  have h1 : Real.exp 2 ≤ 3 * N := by
    have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  have h2 := Real.log_le_log (Real.exp_pos 2) h1
  rwa [Real.log_exp] at h2

private lemma abs_exp_sub_one_le {x : ℝ} (hx : |x| ≤ 1) : |Real.exp x - 1| ≤ 2 * |x| := by
  have hb := Real.exp_bound hx (n := 1) (by omega)
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    pow_one, Nat.factorial_one, one_mul] at hb
  norm_num at hb
  linarith

private lemma wheelWeight_zero_eq_zero {z B : ℕ} (hz : 2 ≤ z) (hBodd : Odd B) :
    wheelWeight z B 0 = 0 := by
  unfold wheelWeight
  have hnot : ¬ Nat.Coprime 0 (VMod z B) := by
    intro hcop
    rw [Nat.coprime_zero_left] at hcop
    have h2 : 2 ∣ VMod z B := two_dvd_VMod hz hBodd
    rw [hcop] at h2
    omega
  exact ite_eq_right hnot

private lemma B_div_totient_le_uAB {A B : ℕ} (hA : 0 < A) (hB : 0 < B) (hcopAB : Nat.Coprime A B) :
    (B : ℝ) / (B.totient : ℝ) ≤ uAB A B := by
  have hAtot_pos : (0 : ℝ) < (A.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hA
  have hAtot_le : (A.totient : ℝ) ≤ (A : ℝ) := by exact_mod_cast Nat.totient_le A
  have hA1 : (1 : ℝ) ≤ (A : ℝ) / (A.totient : ℝ) := (one_le_div hAtot_pos).mpr hAtot_le
  have hBnn : 0 ≤ (B : ℝ) / (B.totient : ℝ) := by positivity
  have hu : uAB A B = ((A : ℝ) / (A.totient : ℝ)) * ((B : ℝ) / (B.totient : ℝ)) := by
    unfold uAB; rw [Nat.cast_mul, Nat.totient_mul hcopAB, Nat.cast_mul]; ring
  rw [hu]
  nlinarith

private lemma wheelCoeff_le_uAB_mul_Vb {z A B : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hcopAB : Nat.Coprime A B) :
    wheelCoeff z B ≤ uAB A B * (VMod z B : ℝ) := by
  have hVtot : (1 : ℝ) ≤ ((VMod z B).totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (VMod_pos z B)
  have hV_le : (VMod z B : ℝ) / ((VMod z B).totient : ℝ) ≤ (VMod z B : ℝ) :=
    div_le_self (Nat.cast_nonneg _) hVtot
  unfold wheelCoeff
  exact mul_le_mul (B_div_totient_le_uAB hA hB hcopAB) hV_le (by positivity)
    (by unfold uAB; positivity)

private lemma wheelCoeff_mul_Qratio_le {z A B : ℕ} (hA : 0 < A) (hB : 0 < B)
    (hcopAB : Nat.Coprime A B) :
    let Vb := VMod z B
    let Q := A * Vb
    wheelCoeff z B * ((Q : ℝ) / (Q.totient : ℝ)) ≤ uAB A B * (Vb : ℝ) ^ 2 := by
  intro Vb Q
  have hVb_tot : (1 : ℝ) ≤ (Vb.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (VMod_pos z B)
  have hVab_tot : (1 : ℝ) ≤ ((VAB z A B).totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (VAB_pos z A B)
  have hVab_le_Vb : (VAB z A B : ℝ) ≤ (Vb : ℝ) := by
    have : VAB z A B ≤ Vb := by
      dsimp only [Vb]; rw [VMod_eq_G_mul_VAB z A B]
      exact Nat.le_mul_of_pos_left _ (VModG_pos z A B)
    exact_mod_cast this
  have hu : uAB A B = ((A : ℝ) / (A.totient : ℝ)) * ((B : ℝ) / (B.totient : ℝ)) := by
    unfold uAB; rw [Nat.cast_mul, Nat.totient_mul hcopAB, Nat.cast_mul]; ring
  have hQ : ((Q : ℝ) / (Q.totient : ℝ)) =
      ((A : ℝ) / (A.totient : ℝ)) * ((VAB z A B : ℝ) / ((VAB z A B).totient : ℝ)) :=
    nat_div_totient_A_mul_VMod hA
  have hprod : wheelCoeff z B * ((Q : ℝ) / (Q.totient : ℝ)) =
      uAB A B * ((Vb : ℝ) / (Vb.totient : ℝ)) * ((VAB z A B : ℝ) / ((VAB z A B).totient : ℝ)) := by
    rw [hQ, hu]; unfold wheelCoeff; ring
  rw [hprod]
  have h1 : (Vb : ℝ) / (Vb.totient : ℝ) ≤ (Vb : ℝ) := div_le_self (Nat.cast_nonneg _) hVb_tot
  have h2 : (VAB z A B : ℝ) / ((VAB z A B).totient : ℝ) ≤ (Vb : ℝ) :=
    (div_le_self (Nat.cast_nonneg _) hVab_tot).trans hVab_le_Vb
  have hu_nn : 0 ≤ uAB A B := by unfold uAB; positivity
  calc uAB A B * ((Vb : ℝ) / (Vb.totient : ℝ)) * ((VAB z A B : ℝ) / ((VAB z A B).totient : ℝ))
      ≤ uAB A B * (Vb : ℝ) * (Vb : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 hu_nn) h2 (by positivity) (by positivity)
    _ = uAB A B * (Vb : ℝ) ^ 2 := by ring

private lemma sum_four_sq_le (a b c d : ℝ) :
    (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]

set_option maxHeartbeats 800000 in
/-- For a fixed AP-stepped coprime set `J' ⊆ Ico j1 j2` with `|J'| ≤ 2 * T`,
bounds the unit-interval `L^2` norm `∫_0^1 ‖D(x) * K(x)‖^2 dx` using GRH grid mean square
and dyadic shell integration on `Q = A * VMod z B`. -/
private theorem step2_grh_integral_le
    {C_grh : ℝ} (hC_grh : 0 < C_grh)
    (hGRH_grid : ∀ (M : ℝ), 3 ≤ M → ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ M →
      ∀ (ξ : ℝ), 0 < ξ → ξ ≤ 2 →
      let L := Real.log (3 * M)
      let w := fun u : ℝ => ((M : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (u : ℂ))
      let F := fun x : ℝ => ∑' k : ℕ, ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
        Real.exp (-(k : ℝ) / M) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))
      let s := fun (b : ℕ) (u : ℝ) =>
        (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * (b : ℂ) / (q : ℂ)))) /
        ((Nat.totient q : ℂ) * w u)
      (∫ u in (-ξ)..ξ, ∑ b ∈ Finset.range q, ‖F ((b : ℝ) / (q : ℝ) + u) - s b u‖ ^ 2) ≤
        C_grh * (q : ℝ) * M * ξ * L ^ 2)
    {A B p0 Vb j1 j2 : ℕ} {M T : ℝ} {sgn : Bool}
    (hA : 1 ≤ A) (hVb : 1 ≤ Vb)
    (hM3 : 3 ≤ M) (hT : 1 ≤ T)
    (hQ_half : ((A * Vb : ℕ) : ℝ) ≤ M / 2)
    (hQ_sq : ((A * Vb : ℕ) : ℝ) ^ 2 ≤ M)
    (hcard : (((Finset.Ico j1 j2).filter (fun j => Nat.Coprime (B * j + p0) Vb)).card : ℝ) ≤ 2 * T) :
    let Q := A * Vb
    let J' := (Finset.Ico j1 j2).filter (fun j => Nat.Coprime (B * j + p0) Vb)
    let a : ℕ → ℝ := fun k =>
      ArithmeticFunction.vonMangoldt k -
        ((Q : ℝ) / (Q.totient : ℝ)) * (if Nat.Coprime k Q then 1 else 0)
    let D : ℝ → ℂ := fun x => ∑' k : ℕ, (a k : ℂ) * Real.exp (-(k : ℝ) / M) * eC ((k : ℝ) * x)
    let K : ℝ → ℂ := fun x => ∑ j ∈ J', eC ((if sgn then -((A * j : ℕ) : ℝ) else ((A * j : ℕ) : ℝ)) * x)
    (∫ x in (0 : ℝ)..1, ‖D x * K x‖ ^ 2) ≤
      4 * (2 * C_grh + 640000) * (Vb : ℝ) * M * T * (Real.log (3 * M)) ^ 2 := by
  intro Q J' a D K
  have hQ_pos : 0 < Q := Nat.mul_pos (by omega) (by omega)
  have hQ1 : 1 ≤ Q := hQ_pos
  have hQR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
  have hAR : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (show 0 < A by omega)
  have hVbR : (0 : ℝ) < (Vb : ℝ) := by exact_mod_cast (show 0 < Vb by omega)
  have hM0 : 0 < M := by linarith
  have hT0 : 0 < T := by linarith
  have hLM_ge1 : 1 ≤ Real.log (3 * M) := by
    have h1 := log_three_N_ge_two hM3; linarith
  -- Define F, Mq, s matching GridMeanSquare
  let w : ℝ → ℂ := fun u => ((M : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (u : ℂ))
  let F : ℝ → ℂ := fun x => ∑' k : ℕ, ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
    Real.exp (-(k : ℝ) / M) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))
  let Mq : ℝ → ℂ := fun x => ((Q : ℂ) / (Q.totient : ℂ)) * ∑' k : ℕ,
    (if Nat.Coprime k Q then (1 : ℂ) else 0) * Real.exp (-(k : ℝ) / M) * eC ((k : ℝ) * x)
  let s : ℕ → ℝ → ℂ := fun b u =>
    (∑ r ∈ (Finset.range Q).filter (fun r => Nat.Coprime r Q),
      Complex.exp (2 * Real.pi * Complex.I * ((r : ℂ) * (b : ℂ) / (Q : ℂ)))) /
    ((Q.totient : ℂ) * w u)
  -- Summability & continuity of D, F, Mq, s, K
  have hF_summable (x : ℝ) :
      Summable (fun k : ℕ => ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
        Real.exp (-(k : ℝ) / M) * eC ((k : ℝ) * x)) := by
    have h1 := summable_exp_decay_complex hM0
      (fun k => ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) * eC ((k : ℝ) * x)) (B := 1) (fun k => by
        rw [norm_mul, norm_eC, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, one_mul]
        by_cases hk : k = 0
        · subst hk; simp
        · calc ArithmeticFunction.vonMangoldt k ≤ Real.log (k : ℝ) := ArithmeticFunction.vonMangoldt_le_log
            _ ≤ (k : ℝ) - 1 := Real.log_le_sub_one_of_pos (by exact_mod_cast (show 0 < k by omega))
            _ ≤ (k : ℝ) + 1 := by linarith)
    exact h1.congr fun k => by ring
  have hM_summable (x : ℝ) :
      Summable (fun k : ℕ => (if Nat.Coprime k Q then (1 : ℂ) else 0) *
        Real.exp (-(k : ℝ) / M) * eC ((k : ℝ) * x)) := by
    have h1 := summable_exp_decay_complex hM0
      (fun k => (if Nat.Coprime k Q then (1 : ℂ) else 0) * eC ((k : ℝ) * x)) (B := 1) (fun k => by
        rw [norm_mul, norm_eC, mul_one, one_mul]
        split_ifs <;> simp <;> positivity)
    exact h1.congr fun k => by ring
  have hD_eq (x : ℝ) : D x = F x - Mq x := by
    dsimp only [D, F, Mq, a]
    have hF_eC : (∑' k : ℕ, ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
        Real.exp (-(k : ℝ) / M) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) =
        ∑' k : ℕ, ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
          Real.exp (-(k : ℝ) / M) * eC ((k : ℝ) * x) := by
      refine tsum_congr fun k => ?_
      unfold eC; congr 2; push_cast; ring
    rw [hF_eC, ← tsum_mul_left, ← (hF_summable x).tsum_sub ((hM_summable x).mul_left _)]
    refine tsum_congr fun k => ?_
    push_cast
    split_ifs <;> simp <;> ring
  have hF_cont : Continuous F := by
    have h1 : F = fun x => ∑' k : ℕ, ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
        Real.exp (-(k : ℝ) / M) * eC ((k : ℝ) * x) := by
      ext x; dsimp only [F]; refine tsum_congr fun k => ?_; unfold eC; congr 2; push_cast; ring
    rw [h1]
    refine continuous_tsum
      (fun k => continuous_const.mul (continuous_eC.comp (continuous_const.mul continuous_id)))
      (hF_summable 0).norm
      (fun k x => by simp only [norm_mul, norm_eC, mul_one, le_refl])
  have hMq_cont : Continuous Mq := by
    refine continuous_const.mul (continuous_tsum
      (fun k => continuous_const.mul (continuous_eC.comp (continuous_const.mul continuous_id)))
      (hM_summable 0).norm
      (fun k x => by simp only [norm_mul, norm_eC, mul_one, le_refl]))
  have hD_cont : Continuous D := by
    have : D = fun x => F x - Mq x := funext hD_eq
    rw [this]; exact hF_cont.sub hMq_cont
  have hK_cont : Continuous K :=
    continuous_sum_aux J' (fun j x => eC ((if sgn then -((A * j : ℕ) : ℝ) else ((A * j : ℕ) : ℝ)) * x))
      (fun _ _ => continuous_eC.comp (continuous_const.mul continuous_id))
  have hw_ne (u : ℝ) : w u ≠ 0 := by
    intro h
    have hre : (w u).re = M⁻¹ := by
      dsimp only [w]
      simp [Complex.sub_re, Complex.mul_re, Complex.inv_re, Complex.normSq_ofReal]
    rw [h, Complex.zero_re] at hre
    exact (inv_pos.mpr hM0).ne' hre.symm
  have hs_cont (b : ℕ) : Continuous (s b) := by
    have hw_cont : Continuous w :=
      continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)
    have hphi_ne : (Q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hQ_pos).ne'
    have hdenom : Continuous (fun u : ℝ => (Q.totient : ℂ) * w u) :=
      Continuous.mul continuous_const hw_cont
    have hinv : Continuous (fun u : ℝ => ((Q.totient : ℂ) * w u)⁻¹) :=
      hdenom.inv₀ fun u => mul_ne_zero hphi_ne (hw_ne u)
    have hmul : Continuous (fun u : ℝ =>
        (∑ r ∈ (Finset.range Q).filter (fun r => Nat.Coprime r Q),
          Complex.exp (2 * Real.pi * Complex.I * ((r : ℂ) * (b : ℂ) / (Q : ℂ)))) *
        ((Q.totient : ℂ) * w u)⁻¹) :=
      Continuous.mul continuous_const hinv
    simpa only [s, div_eq_mul_inv] using hmul
  -- Periodicity of ‖D x * K x‖^2
  have hper : ∀ x : ℝ, ‖D (x + 1) * K (x + 1)‖ ^ 2 = ‖D x * K x‖ ^ 2 := by
    intro x
    have hD1 : D (x + 1) = D x := by
      dsimp only [D]; refine tsum_congr fun k => ?_
      have : (k : ℝ) * (x + 1) = (k : ℝ) * x + ((k : ℤ) : ℝ) := by push_cast; ring
      rw [this, eC_add, eC_int, mul_one]
    have hK1 : K (x + 1) = K x := by
      dsimp only [K]; refine Finset.sum_congr rfl fun j _ => ?_
      cases sgn
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have : ((A * j : ℕ) : ℝ) * (x + 1) = ((A * j : ℕ) : ℝ) * x + (((A * j : ℕ) : ℤ) : ℝ) := by
          push_cast; ring
        rw [this, eC_add, eC_int, mul_one]
      · simp only [↓reduceIte]
        have : -((A * j : ℕ) : ℝ) * (x + 1) = -((A * j : ℕ) : ℝ) * x + ((-((A * j : ℕ) : ℤ) : ℤ) : ℝ) := by
          push_cast; ring
        rw [this, eC_add, eC_int, mul_one]
    rw [hD1, hK1]
  -- Grid decomposition on [0, 1] with step 1 / Q
  let R : ℝ := 1 / (2 * (Q : ℝ))
  have hR_pos : 0 < R := by positivity
  have hR_le1 : R ≤ 1 := by
    dsimp only [R]
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
    linarith
  rw [integral_unit_eq_sum_grid hQ1 (fun x => ‖D x * K x‖ ^ 2) ((hD_cont.mul hK_cont).norm.pow 2) hper]
  -- Define continuous envelope K_sq(u) and upper grid function g_upper(u)
  let ξ0 : ℝ := 1 / (2 * (A : ℝ) * T)
  have hξ0_pos : 0 < ξ0 := by positivity
  let K_sq : ℝ → ℝ := fun u => 1 / (4 * (max (ξ0 / 2) |u|) ^ 2)
  have hK_sq_cont : Continuous K_sq := by
    dsimp only [K_sq]
    refine continuous_const.div (continuous_const.mul ((continuous_const.max continuous_abs).pow 2)) fun u => ?_
    have hm_pos : 0 < max (ξ0 / 2) |u| := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    exact mul_ne_zero (four_ne_zero) (pow_ne_zero 2 hm_pos.ne')
  have hK_sq_nn (u : ℝ) : 0 ≤ K_sq u := by dsimp only [K_sq]; positivity
  have hK_sq_cap (u : ℝ) : K_sq u ≤ (1 / ξ0) ^ 2 := by
    dsimp only [K_sq]
    have hm : ξ0 / 2 ≤ max (ξ0 / 2) |u| := le_max_left _ _
    have h4 : ξ0 ^ 2 ≤ 4 * (max (ξ0 / 2) |u|) ^ 2 := by nlinarith
    calc 1 / (4 * (max (ξ0 / 2) |u|) ^ 2) ≤ 1 / ξ0 ^ 2 := one_div_le_one_div_of_le (by positivity) h4
      _ = (1 / ξ0) ^ 2 := (one_div_pow ξ0 2).symm
  have hK_sq_decay (u : ℝ) (hu0 : u ≠ 0) (_ : |u| ≤ R) : K_sq u ≤ 1 / (4 * u ^ 2) := by
    dsimp only [K_sq]
    have hm : |u| ≤ max (ξ0 / 2) |u| := le_max_right _ _
    have h4 : 4 * u ^ 2 ≤ 4 * (max (ξ0 / 2) |u|) ^ 2 := by
      have hsq : |u| ^ 2 ≤ (max (ξ0 / 2) |u|) ^ 2 := pow_le_pow_left₀ (abs_nonneg u) hm 2
      rw [sq_abs] at hsq; linarith
    exact one_div_le_one_div_of_le (by positivity) h4
  have hAK_le (b : ℕ) (u : ℝ) (hu : |u| ≤ R) :
      (A : ℝ) ^ 2 * ‖K ((b : ℝ) / (Q : ℝ) + u)‖ ^ 2 ≤ K_sq u := by
    by_cases hsmall : |u| ≤ ξ0 / 2
    · have hmax : max (ξ0 / 2) |u| = ξ0 / 2 := max_eq_left hsmall
      have hK_val : K_sq u = 4 * (A : ℝ) ^ 2 * T ^ 2 := by
        dsimp only [K_sq]; rw [hmax]; dsimp only [ξ0]; field_simp [hAR.ne', hT0.ne']; ring
      rw [hK_val]
      have hK_triv : ‖K ((b : ℝ) / (Q : ℝ) + u)‖ ≤ 2 * T := by
        dsimp only [K]
        calc ‖∑ j ∈ J', eC ((if sgn then -((A * j : ℕ) : ℝ) else ((A * j : ℕ) : ℝ)) * ((b : ℝ) / (Q : ℝ) + u))‖
            ≤ ∑ j ∈ J', ‖eC ((if sgn then -((A * j : ℕ) : ℝ) else ((A * j : ℕ) : ℝ)) * ((b : ℝ) / (Q : ℝ) + u))‖ :=
              norm_sum_le _ _
          _ = (J'.card : ℝ) := by simp [norm_eC]
          _ ≤ 2 * T := hcard
      have hsq : ‖K ((b : ℝ) / (Q : ℝ) + u)‖ ^ 2 ≤ (2 * T) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hK_triv 2
      nlinarith
    · push Not at hsmall
      have hu0 : u ≠ 0 := by intro h; rw [h, abs_zero] at hsmall; linarith
      have hmax : max (ξ0 / 2) |u| = |u| := max_eq_right hsmall.le
      have hK_val : K_sq u = 1 / (4 * u ^ 2) := by
        dsimp only [K_sq]; rw [hmax, sq_abs]
      rw [hK_val]
      have hK_dec : ‖K ((b : ℝ) / (Q : ℝ) + u)‖ ≤ 1 / (2 * (A : ℝ) * |u|) := by
        have hsgn_ch : (if sgn then (-1 : ℝ) else 1) = 1 ∨ (if sgn then (-1 : ℝ) else 1) = -1 := by
          cases sgn <;> simp
        have hK_rw : K ((b : ℝ) / (Q : ℝ) + u) =
            ∑ j ∈ J', eC ((if sgn then (-1 : ℝ) else 1) * ((A * j : ℕ) : ℝ) *
              ((b : ℝ) / ((A * Vb : ℕ) : ℝ) + u)) := by
          dsimp only [K, Q]
          refine Finset.sum_congr rfl fun j _ => ?_
          cases sgn <;> simp <;> ring
        rw [hK_rw]
        exact norm_kernel_ap_Ico_le (B := B) (p0 := p0) (j1 := j1) (j2 := j2) (b := b)
          hA hVb hsgn_ch hu0 (by simpa [R, Q] using hu)
      have hsq : ‖K ((b : ℝ) / (Q : ℝ) + u)‖ ^ 2 ≤ (1 / (2 * (A : ℝ) * |u|)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hK_dec 2
      have hA_mul := mul_le_mul_of_nonneg_left hsq (sq_nonneg (A : ℝ))
      have hrhs : (A : ℝ) ^ 2 * (1 / (2 * (A : ℝ) * |u|)) ^ 2 = 1 / (4 * u ^ 2) := by
        rw [one_div_pow, mul_pow, mul_pow, sq_abs]
        field_simp [hAR.ne', hu0]
        ring
      linarith
  -- Upper grid function g_upper(u)
  let g_upper : ℝ → ℝ := fun u =>
    ∑ b ∈ Finset.range Q, (2 * ‖F ((b : ℝ) / (Q : ℝ) + u) - s b u‖ ^ 2 + 2 * (400 * (Q : ℝ)) ^ 2)
  have hg_cont : Continuous g_upper :=
    continuous_sum_aux (Finset.range Q)
      (fun b u => 2 * ‖F ((b : ℝ) / (Q : ℝ) + u) - s b u‖ ^ 2 + 2 * (400 * (Q : ℝ)) ^ 2)
      (fun b _ => (continuous_const.mul (((hF_cont.comp (continuous_const.add continuous_id)).sub (hs_cont b)).norm.pow 2)).add continuous_const)
  have hg_nn (u : ℝ) : 0 ≤ g_upper u := Finset.sum_nonneg fun _ _ => by positivity
  have hD_le_g (b : ℕ) (u : ℝ) (hu : |u| ≤ R) :
      ‖D ((b : ℝ) / (Q : ℝ) + u)‖ ^ 2 ≤
        2 * ‖F ((b : ℝ) / (Q : ℝ) + u) - s b u‖ ^ 2 + 2 * (400 * (Q : ℝ)) ^ 2 := by
    rw [hD_eq]
    have htri : ‖F ((b : ℝ) / (Q : ℝ) + u) - Mq ((b : ℝ) / (Q : ℝ) + u)‖ ≤
        ‖F ((b : ℝ) / (Q : ℝ) + u) - s b u‖ + ‖Mq ((b : ℝ) / (Q : ℝ) + u) - s b u‖ := by
      have heq : F ((b : ℝ) / (Q : ℝ) + u) - Mq ((b : ℝ) / (Q : ℝ) + u) =
          (F ((b : ℝ) / (Q : ℝ) + u) - s b u) - (Mq ((b : ℝ) / (Q : ℝ) + u) - s b u) := by ring
      rw [heq]; exact norm_sub_le _ _
    have hMs : ‖Mq ((b : ℝ) / (Q : ℝ) + u) - s b u‖ ≤ 400 * (Q : ℝ) := by
      have hsb_eq : s b u =
          (∑ r ∈ (Finset.range Q).filter (fun r => Nat.Coprime r Q),
            eC ((r : ℝ) * (b : ℝ) / (Q : ℝ))) / ((Q.totient : ℂ) * w u) := by
        dsimp only [s]; congr 1; refine Finset.sum_congr rfl fun r _ => ?_
        unfold eC; congr 1; push_cast; ring
      rw [hsb_eq]
      exact norm_M_sub_s_le hM3 hQ1 hQ_half (by simpa [R] using hu)
    have htri2 : ‖F ((b : ℝ) / (Q : ℝ) + u) - Mq ((b : ℝ) / (Q : ℝ) + u)‖ ≤
        ‖F ((b : ℝ) / (Q : ℝ) + u) - s b u‖ + 400 * (Q : ℝ) := by linarith [htri, hMs]
    have hsq : ‖F ((b : ℝ) / (Q : ℝ) + u) - Mq ((b : ℝ) / (Q : ℝ) + u)‖ ^ 2 ≤
        (‖F ((b : ℝ) / (Q : ℝ) + u) - s b u‖ + 400 * (Q : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri2 2
    nlinarith [sq_nonneg (‖F ((b : ℝ) / (Q : ℝ) + u) - s b u‖ - 400 * (Q : ℝ))]
  -- Bound the grid integral by (1 / A^2) * ∫_{-R}^R g_upper u * K_sq u
  have hsum_int_le :
      (∑ b ∈ Finset.range Q, ∫ u in (-1 / (2 * (Q : ℝ)))..(1 / (2 * (Q : ℝ))),
        ‖D ((b : ℝ) / (Q : ℝ) + u) * K ((b : ℝ) / (Q : ℝ) + u)‖ ^ 2) ≤
      (1 / (A : ℝ) ^ 2) * ∫ u in (-R)..R, g_upper u * K_sq u := by
    have hA2_pos : 0 < (A : ℝ) ^ 2 := by positivity
    rw [← intervalIntegral.integral_const_mul]
    have hlhs_swap :
        (∑ b ∈ Finset.range Q, ∫ u in (-1 / (2 * (Q : ℝ)))..(1 / (2 * (Q : ℝ))),
          ‖D ((b : ℝ) / (Q : ℝ) + u) * K ((b : ℝ) / (Q : ℝ) + u)‖ ^ 2) =
        ∫ u in (-R)..R, ∑ b ∈ Finset.range Q,
          ‖D ((b : ℝ) / (Q : ℝ) + u) * K ((b : ℝ) / (Q : ℝ) + u)‖ ^ 2 := by
      have hneg : (-1 : ℝ) / (2 * (Q : ℝ)) = -R := by dsimp only [R]; ring
      simp_rw [hneg]
      rw [← intervalIntegral_finset_sum_aux]
      intro b _
      exact (((hD_cont.comp (continuous_const.add continuous_id)).mul
        (hK_cont.comp (continuous_const.add continuous_id))).norm.pow 2).intervalIntegrable _ _
    rw [hlhs_swap]
    refine intervalIntegral.integral_mono_on (by linarith)
      ((continuous_sum_aux _ _ fun b _ => ((hD_cont.comp (continuous_const.add continuous_id)).mul
        (hK_cont.comp (continuous_const.add continuous_id))).norm.pow 2).intervalIntegrable _ _)
      ((continuous_const.mul (hg_cont.mul hK_sq_cont)).intervalIntegrable _ _) fun u hu => ?_
    have hu_abs : |u| ≤ R := by rw [abs_le]; exact ⟨hu.1, hu.2⟩
    have hsum_pt :
        (∑ b ∈ Finset.range Q, ‖D ((b : ℝ) / (Q : ℝ) + u) * K ((b : ℝ) / (Q : ℝ) + u)‖ ^ 2) ≤
        (1 / (A : ℝ) ^ 2) * (g_upper u * K_sq u) := by
      rw [show (1 / (A : ℝ) ^ 2) * (g_upper u * K_sq u) =
          ∑ b ∈ Finset.range Q,
            (2 * ‖F ((b : ℝ) / (Q : ℝ) + u) - s b u‖ ^ 2 + 2 * (400 * (Q : ℝ)) ^ 2) *
              ((1 / (A : ℝ) ^ 2) * K_sq u) by
        dsimp only [g_upper]; rw [← Finset.sum_mul]; ring]
      refine Finset.sum_le_sum fun b _ => ?_
      rw [norm_mul, mul_pow]
      have hK_b : ‖K ((b : ℝ) / (Q : ℝ) + u)‖ ^ 2 ≤ (1 / (A : ℝ) ^ 2) * K_sq u := by
        have := hAK_le b u hu_abs
        rw [one_div_mul_eq_div, le_div_iff₀ hA2_pos]; linarith
      exact mul_le_mul (hD_le_g b u hu_abs) hK_b (sq_nonneg _) (by positivity)
    exact hsum_pt
  -- Bound ∫_{-ξ}^ξ g_upper u ≤ A_grid * ξ for all 0 < ξ ≤ 2
  let A_grid : ℝ := (2 * C_grh + 640000) * (Q : ℝ) * M * (Real.log (3 * M)) ^ 2
  have hA_grid_nn : 0 ≤ A_grid := by dsimp only [A_grid]; positivity
  have hg_grid (ξ : ℝ) (hξ0' : 0 < ξ) (hξ2 : ξ ≤ 2) :
      (∫ u in (-ξ)..ξ, g_upper u) ≤ A_grid * ξ := by
    have hsplit (u : ℝ) : g_upper u =
        2 * (∑ b ∈ Finset.range Q, ‖F ((b : ℝ) / (Q : ℝ) + u) - s b u‖ ^ 2) +
          (Q : ℝ) * (2 * (400 * (Q : ℝ)) ^ 2) := by
      dsimp only [g_upper]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp_rw [hsplit]
    have hint1 : IntervalIntegrable
        (fun u : ℝ => 2 * ∑ b ∈ Finset.range Q, ‖F ((b : ℝ) / (Q : ℝ) + u) - s b u‖ ^ 2)
        volume (-ξ) ξ :=
      (continuous_const.mul (continuous_sum_aux _ _ fun b _ =>
        ((hF_cont.comp (continuous_const.add continuous_id)).sub (hs_cont b)).norm.pow 2)).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun _ : ℝ => (Q : ℝ) * (2 * (400 * (Q : ℝ)) ^ 2)) volume (-ξ) ξ :=
      continuous_const.intervalIntegrable _ _
    rw [intervalIntegral.integral_add hint1 hint2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    have hgrh := hGRH_grid M hM3 Q hQ1 (by linarith) ξ hξ0' hξ2
    have hQ3_le : (Q : ℝ) ^ 3 ≤ (Q : ℝ) * M * (Real.log (3 * M)) ^ 2 := by
      have hL2 : 1 ≤ (Real.log (3 * M)) ^ 2 := by nlinarith
      calc (Q : ℝ) ^ 3 = (Q : ℝ) * (Q : ℝ) ^ 2 := by ring
        _ ≤ (Q : ℝ) * M := mul_le_mul_of_nonneg_left hQ_sq hQR.le
        _ = (Q : ℝ) * M * 1 := (mul_one _).symm
        _ ≤ (Q : ℝ) * M * (Real.log (3 * M)) ^ 2 := mul_le_mul_of_nonneg_left hL2 (by positivity)
    have hconst_eq : (ξ - -ξ) * ((Q : ℝ) * (2 * (400 * (Q : ℝ)) ^ 2)) = 640000 * (Q : ℝ) ^ 3 * ξ := by ring
    rw [hconst_eq]
    have hterm2 : 640000 * (Q : ℝ) ^ 3 * ξ ≤ 640000 * ((Q : ℝ) * M * (Real.log (3 * M)) ^ 2) * ξ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ3_le (by norm_num)) hξ0'.le
    dsimp only [A_grid]
    linarith
  -- Apply dyadic_shell_integral_le
  have hdyad := dyadic_shell_integral_le hg_cont hK_sq_cont hg_nn hK_sq_nn
    hR_pos hR_le1 hξ0_pos hA_grid_nn hK_sq_cap hK_sq_decay hg_grid
  calc
    (∑ b ∈ Finset.range Q, ∫ u in (-1 / (2 * (Q : ℝ)))..(1 / (2 * (Q : ℝ))),
        ‖D ((b : ℝ) / (Q : ℝ) + u) * K ((b : ℝ) / (Q : ℝ) + u)‖ ^ 2)
      ≤ (1 / (A : ℝ) ^ 2) * ∫ u in (-R)..R, g_upper u * K_sq u := hsum_int_le
    _ ≤ (1 / (A : ℝ) ^ 2) * (2 * A_grid / ξ0) := mul_le_mul_of_nonneg_left hdyad (by positivity)
    _ = 4 * (2 * C_grh + 640000) * (Vb : ℝ) * M * T * (Real.log (3 * M)) ^ 2 := by
        dsimp only [A_grid, ξ0, Q]
        rw [Nat.cast_mul]
        field_simp [hAR.ne', hT0.ne']
        ring

set_option maxHeartbeats 1200000 in
/-- Single residue class `r ∈ (ZMod B)ˣ` bound in Step 2. -/
private theorem step2_class_l2_le
    {C_grh : ℝ} (hC_grh : 0 < C_grh)
    (hGRH_grid : ∀ (M : ℝ), 3 ≤ M → ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ M →
      ∀ (ξ : ℝ), 0 < ξ → ξ ≤ 2 →
      let L := Real.log (3 * M)
      let w := fun u : ℝ => ((M : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (u : ℂ))
      let F := fun x : ℝ => ∑' k : ℕ, ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
        Real.exp (-(k : ℝ) / M) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))
      let s := fun (b : ℕ) (u : ℝ) =>
        (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * (b : ℂ) / (q : ℂ)))) /
        ((Nat.totient q : ℂ) * w u)
      (∫ u in (-ξ)..ξ, ∑ b ∈ Finset.range q, ‖F ((b : ℝ) / (q : ℝ) + u) - s b u‖ ^ 2) ≤
        C_grh * (q : ℝ) * M * ξ * L ^ 2)
    {A B z r : ℕ} {N h lo hi : ℝ} {sgn lc rc : Bool}
    (hA : 0 < A) (hB : 0 < B) (hBodd : Odd B) (hcopAB : Nat.Coprime A B)
    (hz : 2 ≤ z) (hr_lt : r < B)
    (hN : 3 ≤ N) (hT_log : (Real.log (3 * N)) ^ 2 ≤ h / (B : ℝ))
    (hAh : (A : ℝ) * h ≤ Real.sqrt N)
    (hVb_sq : (VMod z B : ℝ) ^ 2 ≤ h / (B : ℝ))
    (hlo : 0 ≤ lo) (hlohi : lo ≤ hi) (hhi : hi ≤ h) :
    let Vb := VMod z B
    let T := h / (B : ℝ)
    let NSr := (NSset A B N).filter (fun n => n % B = r)
    let f : ℕ → ℝ := fun p => if inInterval lo hi lc rc p then wheelWeight z B p else 0
    ∑ n ∈ NSr, (Rw sgn A B (Nat.floor h) f n -
      (hi - lo) / (B : ℝ) * uAB A B * Sq (VAB z A B) n) ^ 2 ≤
      4 * ((wheelCoeff z B) ^ 2 * (Real.log (3 * N)) ^ 2 * (64 * T ^ 2 * Real.sqrt (3 * N / (B : ℝ))) +
        (NSr.card : ℝ) * (16 * uAB A B * (Vb : ℝ) ^ 2 * T * Real.log (3 * N) * ((A : ℝ) * h / N)) ^ 2 +
        (wheelCoeff z B) ^ 2 * Real.exp 6 * (4 * (2 * C_grh + 640000) * (Vb : ℝ) * (N / (B : ℝ)) * T * (Real.log (3 * N)) ^ 2) +
        (NSr.card : ℝ) * (8 * uAB A B * (Vb : ℝ) ^ 3) ^ 2) := by
  intro Vb T NSr f
  have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hAR : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hVb_pos : 0 < Vb := VMod_pos z B
  have hVbR : (0 : ℝ) < (Vb : ℝ) := by exact_mod_cast hVb_pos
  have hN0 : 0 < N := by linarith
  have hlog3N_ge2 : 2 ≤ Real.log (3 * N) := log_three_N_ge_two hN
  have hT_ge4 : 4 ≤ T := by dsimp only [T]; nlinarith
  have hT_pos : 0 < T := by linarith
  have hB_le_h4 : (B : ℝ) ≤ h / 4 := by
    have : 4 * (B : ℝ) ≤ h := (le_div_iff₀ hBR).mp hT_ge4
    linarith
  have hh_pos : 0 < h := by linarith
  have hsqrtN_le_N : Real.sqrt N ≤ N := by
    rw [Real.sqrt_le_iff]; exact ⟨hN0.le, by nlinarith⟩
  have h54_sqrtN : (5 / 4 : ℝ) * Real.sqrt N < N := by
    have hsq : ((5 / 4 : ℝ) * Real.sqrt N) ^ 2 < N ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hN0.le]; nlinarith
    nlinarith [Real.sqrt_nonneg N]
  -- Parameters M = N / B, Q = A * Vb
  set M : ℝ := N / (B : ℝ)
  set Q : ℕ := A * Vb
  have hQ_pos : 0 < Q := Nat.mul_pos hA hVb_pos
  have hM_ge3 : 3 ≤ M := by
    have h4B : 4 * (B : ℝ) ≤ Real.sqrt N := by
      have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
      have h4Bh : 4 * (B : ℝ) ≤ h := by linarith
      nlinarith
    have h4sq : 4 * Real.sqrt N ≤ M := by
      dsimp only [M]; rw [le_div_iff₀ hBR]
      have : 4 * (B : ℝ) * Real.sqrt N ≤ Real.sqrt N * Real.sqrt N :=
        mul_le_mul_of_nonneg_right h4B (Real.sqrt_nonneg N)
      rw [Real.mul_self_sqrt hN0.le] at this; linarith
    have h3 : (3 : ℝ) ≤ 4 * Real.sqrt N := by
      have hsq : (3 : ℝ) ^ 2 ≤ (4 * Real.sqrt N) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hN0.le]; linarith
      nlinarith [Real.sqrt_nonneg N]
    linarith
  have hM0 : 0 < M := by linarith
  have hM_le_N : M ≤ N := div_le_self hN0.le (by exact_mod_cast hB)
  have hlogM_le_N : Real.log (3 * M) ≤ Real.log (3 * N) :=
    Real.log_le_log (by positivity) (by linarith)
  have hQ_half : (Q : ℝ) ≤ M / 2 := by
    have h2Vb : 2 * (Vb : ℝ) ≤ T := by
      have hsq : (2 * (Vb : ℝ)) ^ 2 ≤ T ^ 2 := by nlinarith
      nlinarith
    have h2BVb : 2 * (B : ℝ) * (Vb : ℝ) ≤ h := by
      have := (le_div_iff₀ hBR).mp h2Vb; linarith
    have h2Q : 2 * (B : ℝ) * (Q : ℝ) ≤ N := by
      dsimp only [Q]; rw [Nat.cast_mul]
      calc 2 * (B : ℝ) * ((A : ℝ) * (Vb : ℝ)) = (A : ℝ) * (2 * (B : ℝ) * (Vb : ℝ)) := by ring
        _ ≤ (A : ℝ) * h := mul_le_mul_of_nonneg_left h2BVb hAR.le
        _ ≤ Real.sqrt N := hAh
        _ ≤ N := hsqrtN_le_N
    dsimp only [M]; rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), le_div_iff₀ hBR]; linarith
  have hQ_sq : (Q : ℝ) ^ 2 ≤ M := by
    have hBVb2 : (B : ℝ) * (Vb : ℝ) ^ 2 ≤ h := by
      have := (le_div_iff₀ hBR).mp hVb_sq; linarith
    have hh_ge1 : (1 : ℝ) ≤ h := by
      have : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
      linarith
    have hQ2B : (Q : ℝ) ^ 2 * (B : ℝ) ≤ N := by
      dsimp only [Q]; rw [Nat.cast_mul]
      calc ((A : ℝ) * (Vb : ℝ)) ^ 2 * (B : ℝ) = (A : ℝ) ^ 2 * ((B : ℝ) * (Vb : ℝ) ^ 2) := by ring
        _ ≤ (A : ℝ) ^ 2 * h := mul_le_mul_of_nonneg_left hBVb2 (sq_nonneg _)
        _ ≤ (A : ℝ) ^ 2 * h ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
        _ = ((A : ℝ) * h) ^ 2 := by ring
        _ ≤ (Real.sqrt N) ^ 2 := pow_le_pow_left₀ (by positivity) hAh 2
        _ = N := Real.sq_sqrt hN0.le
    dsimp only [M]; rw [le_div_iff₀ hBR]; exact hQ2B
  -- Step 1: Choose unique p0 < B solving B | (if sgn then r + A*p0 else r - A*p0)
  have : NeZero B := ⟨hB.ne'⟩
  let uA : (ZMod B)ˣ := ZMod.unitOfCoprime A hcopAB
  let p0 : ℕ := (if sgn then -(uA⁻¹ * (r : ZMod B)) else uA⁻¹ * (r : ZMod B)).val
  have hp0_lt : p0 < B := ZMod.val_lt _
  have hp0_zmod : (A : ZMod B) * (p0 : ZMod B) = if sgn then -(r : ZMod B) else (r : ZMod B) := by
    dsimp only [p0]
    rw [ZMod.natCast_zmod_val]
    have huA : (A : ZMod B) = (uA : ZMod B) := (ZMod.coe_unitOfCoprime A hcopAB).symm
    rw [huA]
    cases sgn
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← mul_assoc, Units.mul_inv, one_mul]
    · simp only [↓reduceIte, mul_neg]
      rw [← mul_assoc, Units.mul_inv, one_mul]
  -- Characterize B ∣ (n ± A*p) ↔ p % B = p0 for n ∈ NSr
  have hdvd_iff (n p : ℕ) (hn : n ∈ NSr) (hle : if sgn then True else A * p ≤ n) :
      B ∣ (if sgn then n + A * p else n - A * p) ↔ p % B = p0 := by
    have hnr : n % B = r := (Finset.mem_filter.mp hn).2
    have hnz : (n : ZMod B) = (r : ZMod B) := by
      rw [← ZMod.natCast_mod n B, hnr]
    have hA_unit : IsUnit (A : ZMod B) := (ZMod.isUnit_iff_coprime A B).mpr hcopAB
    have hp_mod : p % B = p0 ↔ (p : ZMod B) = (p0 : ZMod B) := by
      rw [← ZMod.natCast_mod p B]
      constructor
      · intro h; rw [h]
      · intro h
        have h1 := congr_arg ZMod.val h
        rw [ZMod.val_natCast_of_lt (Nat.mod_lt p hB), ZMod.val_natCast_of_lt hp0_lt] at h1
        exact h1
    rw [hp_mod]
    cases sgn
    · simp only [Bool.false_eq_true, ↓reduceIte] at hle ⊢
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle, Nat.cast_mul, sub_eq_zero, hnz,
        ← (by simpa using hp0_zmod : (A : ZMod B) * (p0 : ZMod B) = (r : ZMod B))]
      exact ⟨fun h => (hA_unit.mul_left_cancel h).symm, fun h => by rw [h]⟩
    · simp only [↓reduceIte]
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, hnz, add_eq_zero_iff_neg_eq]
      have h1 : (A : ZMod B) * (p0 : ZMod B) = -(r : ZMod B) := by simpa using hp0_zmod
      rw [← h1]
      exact ⟨fun h => (hA_unit.mul_left_cancel h).symm, fun h => by rw [h]⟩
  -- Step 2: Convert interval filter to Ioc x1 x2 and AP index set to Ico j1 j2
  obtain ⟨x1, x2, hx12, hx2_le, hTS_eq, hlen_x⟩ :=
    interval_filter_eq_Ioc (lc := lc) (rc := rc) hlo hlohi hhi
  obtain ⟨j1, j2, hj12, hj2_le, hIco_iff, hlen_j⟩ :=
    interval_ap_eq_Ico (p0 := p0) hB hp0_lt hx12 hlen_x
  set J' : Finset ℕ := (Finset.Ico j1 j2).filter (fun j => Nat.Coprime (B * j + p0) Vb)
  have hJ'_card : (J'.card : ℝ) ≤ 2 * T := by
    have hc1 : J'.card ≤ j2 - j1 := by
      calc J'.card ≤ (Finset.Ico j1 j2).card := Finset.card_filter_le _ _
        _ = j2 - j1 := Nat.card_Ico j1 j2
    have hdiff : ((j2 - j1 : ℕ) : ℝ) ≤ (hi - lo) / (B : ℝ) + 4 := by
      have := (abs_le.mp hlen_j).2; linarith
    have hhl : (hi - lo) / (B : ℝ) ≤ T := div_le_div_of_nonneg_right (by linarith) hBR.le
    calc (J'.card : ℝ) ≤ ((j2 - j1 : ℕ) : ℝ) := by exact_mod_cast hc1
      _ ≤ (hi - lo) / (B : ℝ) + 4 := hdiff
      _ ≤ T + 4 := by linarith
      _ ≤ 2 * T := by linarith
  -- Bound B*j + p0 for j < j2
  have hAp_lt_n (n : ℕ) (hn : n ∈ NSr) (j : ℕ) (hj : j < j2) :
      A * (B * j + p0) < n := by
    have hn_NS : n ∈ NSset A B N := (Finset.mem_filter.mp hn).1
    have hn_gtN : N < (n : ℝ) := by
      have h1 : Nat.floor N + 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn_NS).1).1
      have h2 : N < ((Nat.floor N + 1 : ℕ) : ℝ) := by
        push_cast; exact Nat.lt_floor_add_one N
      exact lt_of_lt_of_le h2 (by exact_mod_cast h1)
    have hBj_le : B * j + p0 ≤ x2 + B := by
      have hj_le : j ≤ x2 / B := by omega
      have h1 : B * j ≤ B * (x2 / B) := Nat.mul_le_mul_left B hj_le
      have h2 : B * (x2 / B) ≤ x2 := Nat.mul_div_le x2 B
      omega
    have hBp_r : ((B * j + p0 : ℕ) : ℝ) ≤ (5 / 4 : ℝ) * h := by
      have hx2_r : (x2 : ℝ) ≤ h := (Nat.cast_le.mpr hx2_le).trans (Nat.floor_le hh_pos.le)
      have h1 : ((B * j + p0 : ℕ) : ℝ) ≤ (x2 : ℝ) + (B : ℝ) := by exact_mod_cast hBj_le
      linarith
    have hAp_r : ((A * (B * j + p0) : ℕ) : ℝ) < (n : ℝ) := by
      rw [Nat.cast_mul]
      calc (A : ℝ) * ((B * j + p0 : ℕ) : ℝ) ≤ (A : ℝ) * ((5 / 4 : ℝ) * h) :=
            mul_le_mul_of_nonneg_left hBp_r hAR.le
        _ = (5 / 4 : ℝ) * ((A : ℝ) * h) := by ring
        _ ≤ (5 / 4 : ℝ) * Real.sqrt N := mul_le_mul_of_nonneg_left hAh (by norm_num)
        _ < N := h54_sqrtN
        _ < (n : ℝ) := hn_gtN
    exact_mod_cast hAp_r
  -- Define m'(n) = (if sgn then n + A*p0 else n - A*p0) / B
  let m' : ℕ → ℕ := fun n => (if sgn then n + A * p0 else n - A * p0) / B
  have hAp0_lt_n (n : ℕ) (hn : n ∈ NSr) : A * p0 < n := by
    have hn_NS : n ∈ NSset A B N := (Finset.mem_filter.mp hn).1
    have hn_gtN : N < (n : ℝ) := by
      have h1 : Nat.floor N + 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn_NS).1).1
      exact lt_of_lt_of_le (by push_cast; exact Nat.lt_floor_add_one N) (by exact_mod_cast h1)
    have h1 : ((A * p0 : ℕ) : ℝ) < (n : ℝ) := by
      rw [Nat.cast_mul]
      have hp0_r : (p0 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hp0_lt.le
      calc (A : ℝ) * (p0 : ℝ) ≤ (A : ℝ) * (B : ℝ) := mul_le_mul_of_nonneg_left hp0_r hAR.le
        _ ≤ (A : ℝ) * h := mul_le_mul_of_nonneg_left (by linarith) hAR.le
        _ ≤ Real.sqrt N := hAh
        _ < N := by linarith
        _ < (n : ℝ) := hn_gtN
    exact_mod_cast h1
  have hBm'_eq (n : ℕ) (hn : n ∈ NSr) :
      B * m' n = if sgn then n + A * p0 else n - A * p0 := by
    have hdvd : B ∣ (if sgn then n + A * p0 else n - A * p0) := by
      rw [hdvd_iff n p0 hn (by cases sgn <;> simp [(hAp0_lt_n n hn).le])]
      exact Nat.mod_eq_of_lt hp0_lt
    exact Nat.mul_div_cancel' hdvd
  have hm'_inj : Set.InjOn m' (NSr : Set ℕ) := by
    intro n1 hn1 n2 hn2 heq
    have h1 := hBm'_eq n1 (Finset.mem_coe.mp hn1)
    have h2 := hBm'_eq n2 (Finset.mem_coe.mp hn2)
    rw [heq] at h1
    have hlt1 := hAp0_lt_n n1 (Finset.mem_coe.mp hn1)
    have hlt2 := hAp0_lt_n n2 (Finset.mem_coe.mp hn2)
    cases sgn <;> simp at h1 h2 <;> omega
  have hq_rel (n : ℕ) (hn : n ∈ NSr) (j : ℕ) (hj : j < j2) :
      (if sgn then True else A * j ≤ m' n ∧ A * (B * j + p0) ≤ n) ∧
      B * (if sgn then m' n + A * j else m' n - A * j) =
        if sgn then n + A * (B * j + p0) else n - A * (B * j + p0) := by
    have hbm := hBm'_eq n hn
    have hAp_le : A * (B * j + p0) ≤ n := (hAp_lt_n n hn j hj).le
    have hAp0_le : A * p0 ≤ n := (hAp0_lt_n n hn).le
    cases sgn
    · simp only [Bool.false_eq_true, ↓reduceIte] at hbm ⊢
      have hAj_le : A * j ≤ m' n := by
        have hBAj : B * (A * j) ≤ B * m' n := by
          rw [hbm]
          have : A * (B * j + p0) = B * (A * j) + A * p0 := by ring
          omega
        exact Nat.le_of_mul_le_mul_left hBAj hB
      refine ⟨⟨hAj_le, hAp_le⟩, ?_⟩
      rw [Nat.mul_sub_left_distrib, hbm]
      have : A * (B * j + p0) = B * (A * j) + A * p0 := by ring
      omega
    · simp only [↓reduceIte] at hbm ⊢
      refine ⟨trivial, ?_⟩
      rw [mul_add, hbm]; ring
  -- Rewrite Rw for n ∈ NSr as wheelCoeff z B * ∑ j ∈ J', wPrime q_j
  have hRw_eq (n : ℕ) (hn : n ∈ NSr) :
      Rw sgn A B (Nat.floor h) f n =
      wheelCoeff z B * ∑ j ∈ J', wPrime (if sgn then m' n + A * j else m' n - A * j) := by
    unfold Rw
    rw [Finset.mul_sum]
    -- Restrict Icc 0 ⌊h⌋ to filter of active terms
    have hzero_term : (if B ∣ (if sgn then n + A * 0 else n - A * 0) ∧ (if sgn then True else A * 0 ≤ n) then
        f 0 * wPrime ((if sgn then n + A * 0 else n - A * 0) / B) else 0) = 0 := by
      split_ifs <;> simp [f, wheelWeight_zero_eq_zero hz hBodd]
    have hIcc_split : Finset.Icc 0 (Nat.floor h) = insert 0 (Finset.Icc 1 (Nat.floor h)) := by
      ext p; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc_split, Finset.sum_insert (by simp), hzero_term, zero_add]
    let Pgood := (Finset.Icc 1 (Nat.floor h)).filter (fun p =>
      inInterval lo hi lc rc p ∧ Nat.Coprime p Vb ∧ B ∣ (if sgn then n + A * p else n - A * p))
    have hAp_Icc_le (p : ℕ) (hp : p ∈ Finset.Icc 1 (Nat.floor h)) : A * p ≤ n := by
      have hn_NS : n ∈ NSset A B N := (Finset.mem_filter.mp hn).1
      have hn_gtN : N < (n : ℝ) := by
        have h1 : Nat.floor N + 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn_NS).1).1
        exact lt_of_lt_of_le (by push_cast; exact Nat.lt_floor_add_one N) (by exact_mod_cast h1)
      have hp_r : (p : ℝ) ≤ h := (Nat.cast_le.mpr (Finset.mem_Icc.mp hp).2).trans (Nat.floor_le hh_pos.le)
      have h1 : ((A * p : ℕ) : ℝ) < (n : ℝ) := by
        rw [Nat.cast_mul]
        calc (A : ℝ) * (p : ℝ) ≤ (A : ℝ) * h := mul_le_mul_of_nonneg_left hp_r hAR.le
          _ ≤ Real.sqrt N := hAh
          _ < N := by linarith
          _ < (n : ℝ) := hn_gtN
      exact le_of_lt (by exact_mod_cast h1)
    have hlhs_filt :
        (∑ p ∈ Finset.Icc 1 (Nat.floor h),
          if B ∣ (if sgn then n + A * p else n - A * p) ∧ (if sgn then True else A * p ≤ n) then
            f p * wPrime ((if sgn then n + A * p else n - A * p) / B)
          else 0) =
        ∑ p ∈ Pgood, wheelCoeff z B * wPrime ((if sgn then n + A * p else n - A * p) / B) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hle_p : if sgn then True else A * p ≤ n := by cases sgn <;> simp [hAp_Icc_le p hp]
      by_cases hdvd : B ∣ (if sgn then n + A * p else n - A * p)
      · by_cases hI : inInterval lo hi lc rc p
        · by_cases hcop : Nat.Coprime p Vb
          · simp [f, wheelWeight, hle_p, hdvd, hI, hcop, Vb]
          · simp [f, wheelWeight, hle_p, hdvd, hI, hcop, Vb]
        · simp [f, hle_p, hdvd, hI]
      · simp [hdvd]
    rw [hlhs_filt]
    refine Finset.sum_nbij' (fun p => p / B) (fun j => B * j + p0) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpI, hIn, hcop, hdvd⟩ := Finset.mem_filter.mp hp
      have hp_mod : p % B = p0 := (hdvd_iff n p hn (by cases sgn <;> simp [hAp_Icc_le p hpI])).mp hdvd
      have hp_eq : B * (p / B) + p0 = p := by
        have := Nat.div_add_mod p B; rwa [hp_mod] at this
      have hp_Ioc : p ∈ Finset.Ioc x1 x2 := by
        rw [← hTS_eq]; exact Finset.mem_filter.mpr ⟨hpI, hIn⟩
      rw [← hp_eq] at hp_Ioc hcop
      exact Finset.mem_filter.mpr ⟨(hIco_iff (p / B)).mp hp_Ioc, hcop⟩
    · intro j hj
      obtain ⟨hjI, hcop⟩ := Finset.mem_filter.mp hj
      have hp_Ioc : B * j + p0 ∈ Finset.Ioc x1 x2 := (hIco_iff j).mpr hjI
      rw [← hTS_eq] at hp_Ioc
      obtain ⟨hpI, hIn⟩ := Finset.mem_filter.mp hp_Ioc
      have hp_mod : (B * j + p0) % B = p0 := by
        rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hp0_lt]
      have hdvd : B ∣ (if sgn then n + A * (B * j + p0) else n - A * (B * j + p0)) :=
        (hdvd_iff n (B * j + p0) hn (by cases sgn <;> simp [hAp_Icc_le _ hpI])).mpr hp_mod
      exact Finset.mem_filter.mpr ⟨hpI, hIn, hcop, hdvd⟩
    · intro p hp
      obtain ⟨hpI, _, _, hdvd⟩ := Finset.mem_filter.mp hp
      have hp_mod : p % B = p0 := (hdvd_iff n p hn (by cases sgn <;> simp [hAp_Icc_le p hpI])).mp hdvd
      have := Nat.div_add_mod p B; rwa [hp_mod] at this
    · intro j _
      rw [Nat.mul_add_div hB, Nat.div_eq_of_lt hp0_lt, add_zero]
    · intro p hp
      obtain ⟨hpI, hIn, _, hdvd⟩ := Finset.mem_filter.mp hp
      have hp_mod : p % B = p0 := (hdvd_iff n p hn (by cases sgn <;> simp [hAp_Icc_le p hpI])).mp hdvd
      have hp_eq : B * (p / B) + p0 = p := by
        have := Nat.div_add_mod p B; rwa [hp_mod] at this
      have hp_Ioc : B * (p / B) + p0 ∈ Finset.Ioc x1 x2 := by
        rw [hp_eq, ← hTS_eq]; exact Finset.mem_filter.mpr ⟨hpI, hIn⟩
      have hj_lt : p / B < j2 := (Finset.mem_Ico.mp ((hIco_iff (p / B)).mp hp_Ioc)).2
      have hrel := (hq_rel n hn (p / B) hj_lt).2
      rw [hp_eq] at hrel
      rw [← hrel, Nat.mul_div_cancel_left _ hB]
  -- Bounds on m'(n) and q_j(n)
  have hm'_le_3M (n : ℕ) (hn : n ∈ NSr) : (m' n : ℝ) ≤ 3 * M := by
    have hn_NS : n ∈ NSset A B N := (Finset.mem_filter.mp hn).1
    have hn_le2N : (n : ℝ) ≤ 2 * N :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hn_NS).1).2).trans (Nat.floor_le (by linarith))
    have hAp0_leN : ((A * p0 : ℕ) : ℝ) ≤ N := by
      have := hAp0_lt_n n hn
      have hp0_r : (p0 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hp0_lt.le
      rw [Nat.cast_mul]
      calc (A : ℝ) * (p0 : ℝ) ≤ (A : ℝ) * (B : ℝ) := mul_le_mul_of_nonneg_left hp0_r hAR.le
        _ ≤ (A : ℝ) * h := mul_le_mul_of_nonneg_left (by linarith) hAR.le
        _ ≤ Real.sqrt N := hAh
        _ ≤ N := hsqrtN_le_N
    have hbm_r : (B : ℝ) * (m' n : ℝ) ≤ 3 * N := by
      have hbm := hBm'_eq n hn
      cases sgn
      · simp only [Bool.false_eq_true, ↓reduceIte] at hbm
        have h1 : B * m' n ≤ n := by omega
        have h2 : (B : ℝ) * (m' n : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
        linarith
      · simp only [↓reduceIte] at hbm
        have h2 : (B : ℝ) * (m' n : ℝ) = (n : ℝ) + ((A * p0 : ℕ) : ℝ) := by exact_mod_cast hbm
        linarith
    dsimp only [M]; rw [show 3 * (N / (B : ℝ)) = 3 * N / (B : ℝ) by ring, le_div_iff₀ hBR]; linarith
  have hqj_bounds (n : ℕ) (hn : n ∈ NSr) (j : ℕ) (hj : j ∈ J') :
      1 ≤ (if sgn then m' n + A * j else m' n - A * j) ∧
      ((if sgn then m' n + A * j else m' n - A * j : ℕ) : ℝ) ≤ 3 * M := by
    have hj_lt : j < j2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).2
    have hrel := (hq_rel n hn j hj_lt).2
    have hn_NS : n ∈ NSset A B N := (Finset.mem_filter.mp hn).1
    have hn_le2N : (n : ℝ) ≤ 2 * N :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hn_NS).1).2).trans (Nat.floor_le (by linarith))
    have hAp_lt : A * (B * j + p0) < n := hAp_lt_n n hn j hj_lt
    have hpos : 0 < if sgn then m' n + A * j else m' n - A * j := by
      by_contra h0
      have heq0 : (if sgn then m' n + A * j else m' n - A * j) = 0 := by omega
      rw [heq0, mul_zero] at hrel
      cases sgn <;> simp at hrel <;> omega
    refine ⟨hpos, ?_⟩
    have hAp_le_N : ((A * (B * j + p0) : ℕ) : ℝ) ≤ N := by
      have hp_Ioc : B * j + p0 ∈ Finset.Ioc x1 x2 := (hIco_iff j).mpr (Finset.mem_filter.mp hj).1
      have hp_le : ((B * j + p0 : ℕ) : ℝ) ≤ h :=
        (Nat.cast_le.mpr ((Finset.mem_Ioc.mp hp_Ioc).2.trans hx2_le)).trans (Nat.floor_le hh_pos.le)
      rw [Nat.cast_mul]
      calc (A : ℝ) * ((B * j + p0 : ℕ) : ℝ) ≤ (A : ℝ) * h := mul_le_mul_of_nonneg_left hp_le hAR.le
        _ ≤ Real.sqrt N := hAh
        _ ≤ N := hsqrtN_le_N
    have hBq_le : (B : ℝ) * ((if sgn then m' n + A * j else m' n - A * j : ℕ) : ℝ) ≤ 3 * N := by
      cases sgn
      · simp only [Bool.false_eq_true, ↓reduceIte] at hrel ⊢
        have h1 : B * (m' n - A * j) ≤ n := by omega
        have h2 : (B : ℝ) * ((m' n - A * j : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
        linarith
      · simp only [↓reduceIte] at hrel ⊢
        have h2 : (B : ℝ) * ((m' n + A * j : ℕ) : ℝ) = (n : ℝ) + ((A * (B * j + p0) : ℕ) : ℝ) := by
          exact_mod_cast hrel
        linarith
    dsimp only [M]; rw [show 3 * (N / (B : ℝ)) = 3 * N / (B : ℝ) by ring, le_div_iff₀ hBR]; linarith
  -- Define the 4 error components for each n ∈ NSr
  let a_fn : ℕ → ℝ := fun k =>
    ArithmeticFunction.vonMangoldt k -
      ((Q : ℝ) / (Q.totient : ℝ)) * (if Nat.Coprime k Q then 1 else 0)
  let E_pp : ℕ → ℝ := fun n =>
    wheelCoeff z B * ∑ j ∈ J',
      (wPrime (if sgn then m' n + A * j else m' n - A * j) -
        ArithmeticFunction.vonMangoldt (if sgn then m' n + A * j else m' n - A * j))
  let E_exp : ℕ → ℝ := fun n =>
    wheelCoeff z B * ∑ j ∈ J',
      a_fn (if sgn then m' n + A * j else m' n - A * j) *
        (1 - Real.exp (((m' n : ℝ) - ((if sgn then m' n + A * j else m' n - A * j : ℕ) : ℝ)) / M))
  let E_grh : ℕ → ℝ := fun n =>
    wheelCoeff z B * Real.exp ((m' n : ℝ) / M) * ∑ j ∈ J',
      a_fn (if sgn then m' n + A * j else m' n - A * j) *
        Real.exp (-((if sgn then m' n + A * j else m' n - A * j : ℕ) : ℝ) / M)
  let E_blk : ℕ → ℝ := fun n =>
    wheelCoeff z B * ((Q : ℝ) / (Q.totient : ℝ)) *
      (∑ j ∈ J', if Nat.Coprime (if sgn then m' n + A * j else m' n - A * j) Q then (1 : ℝ) else 0) -
    (hi - lo) / (B : ℝ) * uAB A B * Sq (VAB z A B) n
  have hdecomp (n : ℕ) (hn : n ∈ NSr) :
      Rw sgn A B (Nat.floor h) f n - (hi - lo) / (B : ℝ) * uAB A B * Sq (VAB z A B) n =
      E_pp n + E_exp n + E_grh n + E_blk n := by
    rw [hRw_eq n hn]
    have hgrh_in : E_grh n = wheelCoeff z B * ∑ j ∈ J',
        a_fn (if sgn then m' n + A * j else m' n - A * j) *
          Real.exp (((m' n : ℝ) - ((if sgn then m' n + A * j else m' n - A * j : ℕ) : ℝ)) / M) := by
      dsimp only [E_grh]
      rw [mul_assoc, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ => ?_
      rw [show ((m' n : ℝ) - ((if sgn then m' n + A * j else m' n - A * j : ℕ) : ℝ)) / M =
        (m' n : ℝ) / M + (-((if sgn then m' n + A * j else m' n - A * j : ℕ) : ℝ) / M) by ring,
        Real.exp_add]; ring
    have hexp_grh : E_exp n + E_grh n = wheelCoeff z B * ∑ j ∈ J',
        a_fn (if sgn then m' n + A * j else m' n - A * j) := by
      rw [hgrh_in]; dsimp only [E_exp]
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun j _ => by ring
    have hadd1 : E_pp n + (E_exp n + E_grh n) =
        wheelCoeff z B * (∑ j ∈ J', wPrime (if sgn then m' n + A * j else m' n - A * j)) -
        wheelCoeff z B * ((Q : ℝ) / (Q.totient : ℝ)) *
          (∑ j ∈ J', if Nat.Coprime (if sgn then m' n + A * j else m' n - A * j) Q then (1 : ℝ) else 0) := by
      rw [hexp_grh]; dsimp only [E_pp, a_fn]
      rw [← mul_add, ← Finset.sum_add_distrib]
      have hinner : (∑ j ∈ J',
          (wPrime (if sgn then m' n + A * j else m' n - A * j) -
            ArithmeticFunction.vonMangoldt (if sgn then m' n + A * j else m' n - A * j) +
            (ArithmeticFunction.vonMangoldt (if sgn then m' n + A * j else m' n - A * j) -
              (Q : ℝ) / (Q.totient : ℝ) *
                if Nat.Coprime (if sgn then m' n + A * j else m' n - A * j) Q then (1 : ℝ) else 0))) =
          (∑ j ∈ J', wPrime (if sgn then m' n + A * j else m' n - A * j)) -
          ((Q : ℝ) / (Q.totient : ℝ)) *
            (∑ j ∈ J', if Nat.Coprime (if sgn then m' n + A * j else m' n - A * j) Q then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hinner]; ring
    dsimp only [E_blk]
    linarith
  -- Term 1 bound: ∑ n ∈ NSr, (E_pp n)^2
  have hterm1 : ∑ n ∈ NSr, (E_pp n) ^ 2 ≤
      (wheelCoeff z B) ^ 2 * (Real.log (3 * N)) ^ 2 * (64 * T ^ 2 * Real.sqrt (3 * N / (B : ℝ))) := by
    let PP := (Finset.Icc 1 (Nat.floor (3 * M))).filter (fun q => ¬ Nat.Prime q ∧ IsPrimePow q)
    have hEpp_pt (n : ℕ) (hn : n ∈ NSr) :
        (E_pp n) ^ 2 ≤ (wheelCoeff z B) ^ 2 * (Real.log (3 * N)) ^ 2 * (2 * T) *
          ∑ j ∈ J', if (if sgn then m' n + A * j else m' n - A * j) ∈ PP then (1 : ℝ) else 0 := by
      have habs : |E_pp n| ≤ wheelCoeff z B * Real.log (3 * N) *
          ∑ j ∈ J', if (if sgn then m' n + A * j else m' n - A * j) ∈ PP then (1 : ℝ) else 0 := by
        dsimp only [E_pp]
        rw [abs_mul, abs_of_pos (wheelCoeff_pos hB), mul_assoc, Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_))
          (wheelCoeff_pos hB).le
        set qj := if sgn then m' n + A * j else m' n - A * j
        have hqbd := hqj_bounds n hn j hj
        by_cases hpr : Nat.Prime qj
        · have hdiff0 : wPrime qj - ArithmeticFunction.vonMangoldt qj = 0 := by
            unfold wPrime; rw [if_pos hpr, ArithmeticFunction.vonMangoldt_apply_prime hpr, sub_self]
          rw [hdiff0, abs_zero]
          split_ifs <;> positivity
        · by_cases hpp : IsPrimePow qj
          · have hmem : qj ∈ PP := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqbd.1, Nat.le_floor hqbd.2⟩, hpr, hpp⟩
            rw [if_pos hmem, mul_one]
            have hw0 : wPrime qj = 0 := by unfold wPrime; rw [if_neg hpr]
            rw [hw0, zero_sub, abs_neg, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            calc ArithmeticFunction.vonMangoldt qj ≤ Real.log (qj : ℝ) := ArithmeticFunction.vonMangoldt_le_log
              _ ≤ Real.log (3 * M) := Real.log_le_log (by exact_mod_cast hqbd.1) hqbd.2
              _ ≤ Real.log (3 * N) := hlogM_le_N
          · have hvm0 : ArithmeticFunction.vonMangoldt qj = 0 := by
              rw [ArithmeticFunction.vonMangoldt_apply, if_neg hpp]
            have hw0 : wPrime qj = 0 := by unfold wPrime; rw [if_neg hpr]
            rw [hw0, hvm0, sub_self, abs_zero]
            split_ifs <;> positivity
      have hcs : (∑ j ∈ J', if (if sgn then m' n + A * j else m' n - A * j) ∈ PP then (1 : ℝ) else 0) ^ 2 ≤
          (J'.card : ℝ) * ∑ j ∈ J', if (if sgn then m' n + A * j else m' n - A * j) ∈ PP then (1 : ℝ) else 0 := by
        have h1 := sq_sum_le_card_mul_sum_sq (s := J')
          (f := fun j => if (if sgn then m' n + A * j else m' n - A * j) ∈ PP then (1 : ℝ) else 0)
        refine h1.trans (le_of_eq ?_)
        congr 1; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> norm_num
      have hsq : (E_pp n) ^ 2 ≤ (wheelCoeff z B * Real.log (3 * N) *
          ∑ j ∈ J', if (if sgn then m' n + A * j else m' n - A * j) ∈ PP then (1 : ℝ) else 0) ^ 2 := by
        rw [← sq_abs (E_pp n)]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hsum_nn : 0 ≤ ∑ j ∈ J', if (if sgn then m' n + A * j else m' n - A * j) ∈ PP then (1 : ℝ) else 0 :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
      calc (E_pp n) ^ 2
          ≤ (wheelCoeff z B) ^ 2 * (Real.log (3 * N)) ^ 2 *
              (∑ j ∈ J', if (if sgn then m' n + A * j else m' n - A * j) ∈ PP then (1 : ℝ) else 0) ^ 2 := by
            linarith [show (wheelCoeff z B * Real.log (3 * N) *
              ∑ j ∈ J', if (if sgn then m' n + A * j else m' n - A * j) ∈ PP then (1 : ℝ) else 0) ^ 2 =
              (wheelCoeff z B) ^ 2 * (Real.log (3 * N)) ^ 2 *
              (∑ j ∈ J', if (if sgn then m' n + A * j else m' n - A * j) ∈ PP then (1 : ℝ) else 0) ^ 2 by ring]
        _ ≤ (wheelCoeff z B) ^ 2 * (Real.log (3 * N)) ^ 2 *
              ((2 * T) * ∑ j ∈ J', if (if sgn then m' n + A * j else m' n - A * j) ∈ PP then (1 : ℝ) else 0) := by
            refine mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_right hJ'_card hsum_nn)) (by positivity)
        _ = _ := by ring
    calc ∑ n ∈ NSr, (E_pp n) ^ 2
        ≤ ∑ n ∈ NSr, (wheelCoeff z B) ^ 2 * (Real.log (3 * N)) ^ 2 * (2 * T) *
            ∑ j ∈ J', if (if sgn then m' n + A * j else m' n - A * j) ∈ PP then (1 : ℝ) else 0 :=
          Finset.sum_le_sum hEpp_pt
      _ = (wheelCoeff z B) ^ 2 * (Real.log (3 * N)) ^ 2 * (2 * T) *
            ∑ j ∈ J', ∑ n ∈ NSr, if (if sgn then m' n + A * j else m' n - A * j) ∈ PP then (1 : ℝ) else 0 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (wheelCoeff z B) ^ 2 * (Real.log (3 * N)) ^ 2 * (2 * T) *
            ∑ _j ∈ J', (16 * Real.sqrt (3 * N / (B : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) (by positivity)
          have hj_lt : j < j2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).2
          let g : ℕ → ℕ := fun n => if sgn then m' n + A * j else m' n - A * j
          have hg_inj : Set.InjOn g (NSr : Set ℕ) := by
            intro n1 hn1 n2 hn2 heq
            have h1 := (hq_rel n1 (Finset.mem_coe.mp hn1) j hj_lt).1
            have h2 := (hq_rel n2 (Finset.mem_coe.mp hn2) j hj_lt).1
            dsimp only [g] at heq
            apply hm'_inj hn1 hn2
            cases sgn <;> simp at h1 h2 heq <;> omega
          have hcard_inj : (NSr.filter (fun n => g n ∈ PP)).card ≤ PP.card := by
            calc (NSr.filter (fun n => g n ∈ PP)).card
                = ((NSr.filter (fun n => g n ∈ PP)).image g).card :=
                  (Finset.card_image_of_injOn (hg_inj.mono (by
                    intro x hx; exact Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1))).symm
              _ ≤ PP.card := Finset.card_le_card fun y hy => by
                  rcases Finset.mem_image.mp hy with ⟨n, hn, rfl⟩
                  exact (Finset.mem_filter.mp hn).2
          rw [Finset.sum_boole]
          have hPP_bd : (PP.card : ℝ) ≤ 16 * Real.sqrt (3 * N / (B : ℝ)) := by
            calc (PP.card : ℝ) ≤ 16 * Real.sqrt (Nat.floor (3 * M) : ℝ) := card_proper_prime_powers_le _
              _ ≤ 16 * Real.sqrt (3 * M) := by
                  gcongr; exact Nat.floor_le (by positivity)
              _ = 16 * Real.sqrt (3 * N / (B : ℝ)) := by
                  dsimp only [M]; congr 2; ring
          exact (Nat.cast_le.mpr hcard_inj).trans hPP_bd
      _ = (wheelCoeff z B) ^ 2 * (Real.log (3 * N)) ^ 2 * (2 * T) *
            ((J'.card : ℝ) * (16 * Real.sqrt (3 * N / (B : ℝ)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (wheelCoeff z B) ^ 2 * (Real.log (3 * N)) ^ 2 * (2 * T) *
            ((2 * T) * (16 * Real.sqrt (3 * N / (B : ℝ)))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hJ'_card (by positivity)) (by positivity)
      _ = (wheelCoeff z B) ^ 2 * (Real.log (3 * N)) ^ 2 * (64 * T ^ 2 * Real.sqrt (3 * N / (B : ℝ))) := by ring
  -- Term 2 bound: ∑ n ∈ NSr, (E_exp n)^2
  have hterm2 : ∑ n ∈ NSr, (E_exp n) ^ 2 ≤
      (NSr.card : ℝ) * (16 * uAB A B * (Vb : ℝ) ^ 2 * T * Real.log (3 * N) * ((A : ℝ) * h / N)) ^ 2 := by
    have hEexp_pt (n : ℕ) (hn : n ∈ NSr) :
        |E_exp n| ≤ 16 * uAB A B * (Vb : ℝ) ^ 2 * T * Real.log (3 * N) * ((A : ℝ) * h / N) := by
      dsimp only [E_exp]
      rw [abs_mul, abs_of_pos (wheelCoeff_pos hB)]
      have hterm_j (j : ℕ) (hj : j ∈ J') :
          |a_fn (if sgn then m' n + A * j else m' n - A * j) *
            (1 - Real.exp (((m' n : ℝ) - ((if sgn then m' n + A * j else m' n - A * j : ℕ) : ℝ)) / M))| ≤
          (Real.log (3 * N) + (Q : ℝ) / (Q.totient : ℝ)) * (2 * ((A : ℝ) * h / N)) := by
        rw [abs_mul]
        set qj := if sgn then m' n + A * j else m' n - A * j
        have hqbd := hqj_bounds n hn j hj
        have ha_bd : |a_fn qj| ≤ Real.log (3 * N) + (Q : ℝ) / (Q.totient : ℝ) := by
          dsimp only [a_fn]
          have hvm_le : ArithmeticFunction.vonMangoldt qj ≤ Real.log (3 * N) := by
            calc ArithmeticFunction.vonMangoldt qj ≤ Real.log (qj : ℝ) := ArithmeticFunction.vonMangoldt_le_log
              _ ≤ Real.log (3 * M) := Real.log_le_log (by exact_mod_cast hqbd.1) hqbd.2
              _ ≤ Real.log (3 * N) := hlogM_le_N
          have hq_nn : 0 ≤ (Q : ℝ) / (Q.totient : ℝ) := by positivity
          have hvm_nn : 0 ≤ ArithmeticFunction.vonMangoldt qj := ArithmeticFunction.vonMangoldt_nonneg
          split_ifs <;> rw [abs_le] <;> constructor <;> linarith
        have hdiff_le : |((m' n : ℝ) - (qj : ℝ)) / M| ≤ (A : ℝ) * h / N := by
          have hj_lt : j < j2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).2
          have hAj_le_m : if sgn then True else A * j ≤ m' n := by
            have := (hq_rel n hn j hj_lt).1; cases sgn <;> simp at this ⊢ <;> exact this.1
          have hdiff_eq : |(m' n : ℝ) - (qj : ℝ)| = ((A * j : ℕ) : ℝ) := by
            dsimp only [qj]
            cases sgn
            · simp only [Bool.false_eq_true, ↓reduceIte] at hAj_le_m ⊢
              rw [Nat.cast_sub hAj_le_m]; simp [abs_of_nonneg]
            · simp only [↓reduceIte, Nat.cast_add]; ring_nf; rw [abs_neg, abs_of_nonneg (by positivity)]
          have hp_Ioc : B * j + p0 ∈ Finset.Ioc x1 x2 := (hIco_iff j).mpr (Finset.mem_filter.mp hj).1
          have hBj_le_h : (B : ℝ) * (j : ℝ) ≤ h := by
            have h1 : B * j ≤ x2 := le_trans (Nat.le_add_right _ _) (Finset.mem_Ioc.mp hp_Ioc).2
            exact (by exact_mod_cast (h1.trans hx2_le) : (B : ℝ) * (j : ℝ) ≤ (Nat.floor h : ℝ)).trans
              (Nat.floor_le hh_pos.le)
          rw [abs_div, abs_of_pos hM0, hdiff_eq, Nat.cast_mul]
          dsimp only [M]
          rw [div_div_eq_mul_div, div_le_div_iff_of_pos_right hN0]
          calc (A : ℝ) * (j : ℝ) * (B : ℝ) = (A : ℝ) * ((B : ℝ) * (j : ℝ)) := by ring
            _ ≤ (A : ℝ) * h := mul_le_mul_of_nonneg_left hBj_le_h hAR.le
        have hdiff_le1 : |((m' n : ℝ) - (qj : ℝ)) / M| ≤ 1 := by
          refine hdiff_le.trans ?_
          rw [div_le_one hN0]; exact hAh.trans hsqrtN_le_N
        have hexp_bd : |1 - Real.exp (((m' n : ℝ) - (qj : ℝ)) / M)| ≤ 2 * ((A : ℝ) * h / N) := by
          rw [abs_sub_comm]
          exact (abs_exp_sub_one_le hdiff_le1).trans (mul_le_mul_of_nonneg_left hdiff_le (by norm_num))
        exact mul_le_mul ha_bd hexp_bd (abs_nonneg _) (by positivity)
      have hwc1 : wheelCoeff z B * Real.log (3 * N) ≤ uAB A B * (Vb : ℝ) ^ 2 * Real.log (3 * N) := by
        have h1 := wheelCoeff_le_uAB_mul_Vb (z := z) hA hB hcopAB
        have hVb1 : (Vb : ℝ) ≤ (Vb : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ (Vb : ℝ) := by exact_mod_cast hVb_pos
          nlinarith
        have hu_nn : 0 ≤ uAB A B := by unfold uAB; positivity
        exact mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left hVb1 hu_nn)) (by linarith)
      have hwc2 : wheelCoeff z B * ((Q : ℝ) / (Q.totient : ℝ)) ≤ uAB A B * (Vb : ℝ) ^ 2 * Real.log (3 * N) := by
        have h1 := wheelCoeff_mul_Qratio_le (z := z) hA hB hcopAB
        have h2 : uAB A B * (Vb : ℝ) ^ 2 ≤ uAB A B * (Vb : ℝ) ^ 2 * Real.log (3 * N) := by
          have hu_nn : 0 ≤ uAB A B := by unfold uAB; positivity
          nlinarith [mul_nonneg hu_nn (sq_nonneg (Vb : ℝ))]
        exact h1.trans h2
      have hu_nn : 0 ≤ uAB A B := by unfold uAB; positivity
      calc wheelCoeff z B * |∑ j ∈ J', a_fn (if sgn then m' n + A * j else m' n - A * j) *
              (1 - Real.exp (((m' n : ℝ) - ((if sgn then m' n + A * j else m' n - A * j : ℕ) : ℝ)) / M))|
          ≤ wheelCoeff z B * ∑ j ∈ J',
              ((Real.log (3 * N) + (Q : ℝ) / (Q.totient : ℝ)) * (2 * ((A : ℝ) * h / N))) :=
            mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_j))
              (wheelCoeff_pos hB).le
        _ = (J'.card : ℝ) * (wheelCoeff z B * Real.log (3 * N) + wheelCoeff z B * ((Q : ℝ) / (Q.totient : ℝ))) *
              (2 * ((A : ℝ) * h / N)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (2 * T) * (2 * uAB A B * (Vb : ℝ) ^ 2 * Real.log (3 * N)) * (2 * ((A : ℝ) * h / N)) := by
            have hmid_nn : 0 ≤ wheelCoeff z B * Real.log (3 * N) + wheelCoeff z B * ((Q : ℝ) / (Q.totient : ℝ)) :=
              (add_nonneg) (mul_nonneg (wheelCoeff_pos hB).le (by linarith))
                (mul_nonneg (wheelCoeff_pos hB).le (by positivity))
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul hJ'_card (by linarith) hmid_nn (by positivity))
              (by positivity)
        _ = 8 * uAB A B * (Vb : ℝ) ^ 2 * T * Real.log (3 * N) * ((A : ℝ) * h / N) := by ring
        _ ≤ 16 * uAB A B * (Vb : ℝ) ^ 2 * T * Real.log (3 * N) * ((A : ℝ) * h / N) := by
            have : 0 ≤ uAB A B * (Vb : ℝ) ^ 2 * T * Real.log (3 * N) * ((A : ℝ) * h / N) := by
              unfold uAB; positivity
            linarith
    calc ∑ n ∈ NSr, (E_exp n) ^ 2
        ≤ ∑ _n ∈ NSr, (16 * uAB A B * (Vb : ℝ) ^ 2 * T * Real.log (3 * N) * ((A : ℝ) * h / N)) ^ 2 :=
          Finset.sum_le_sum fun n hn => by
            rw [← sq_abs (E_exp n)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hEexp_pt n hn) 2
      _ = (NSr.card : ℝ) * (16 * uAB A B * (Vb : ℝ) ^ 2 * T * Real.log (3 * N) * ((A : ℝ) * h / N)) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
  -- Term 3 bound: ∑ n ∈ NSr, (E_grh n)^2 via Bessel + step2_grh_integral_le
  have hterm3 : ∑ n ∈ NSr, (E_grh n) ^ 2 ≤
      (wheelCoeff z B) ^ 2 * Real.exp 6 *
        (4 * (2 * C_grh + 640000) * (Vb : ℝ) * M * T * (Real.log (3 * N)) ^ 2) := by
    let D : ℝ → ℂ := fun x => ∑' k : ℕ, (a_fn k : ℂ) * Real.exp (-(k : ℝ) / M) * eC ((k : ℝ) * x)
    let K : ℝ → ℂ := fun x => ∑ j ∈ J', eC ((if sgn then -((A * j : ℕ) : ℝ) else ((A * j : ℕ) : ℝ)) * x)
    have ha_growth (k : ℕ) : |a_fn k| ≤ (1 + (Q : ℝ)) * ((k : ℝ) + 1) := by
      dsimp only [a_fn]
      have hvm : ArithmeticFunction.vonMangoldt k ≤ (k : ℝ) + 1 := by
        by_cases hk : k = 0
        · subst hk; simp
        · calc ArithmeticFunction.vonMangoldt k ≤ Real.log (k : ℝ) := ArithmeticFunction.vonMangoldt_le_log
            _ ≤ (k : ℝ) - 1 := Real.log_le_sub_one_of_pos (by exact_mod_cast (show 0 < k by omega))
            _ ≤ (k : ℝ) + 1 := by linarith
      have hQ_le : (Q : ℝ) / (Q.totient : ℝ) ≤ (Q : ℝ) :=
        div_le_self (Nat.cast_nonneg _) (by exact_mod_cast Nat.totient_pos.mpr hQ_pos)
      have hvm_nn : 0 ≤ ArithmeticFunction.vonMangoldt k := ArithmeticFunction.vonMangoldt_nonneg
      have hQr_nn : 0 ≤ (Q : ℝ) / (Q.totient : ℝ) := by positivity
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      split_ifs <;> rw [abs_le] <;> constructor <;> nlinarith
    have hD_cont : Continuous D := by
      have hsum_bd : ∀ k : ℕ, ∀ x : ℝ,
          ‖(a_fn k : ℂ) * Real.exp (-(k : ℝ) / M) * eC ((k : ℝ) * x)‖ ≤
            |a_fn k| * Real.exp (-(k : ℝ) / M) := fun k x => by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_eC, mul_one]
      have hsum_norm : Summable (fun k : ℕ => |a_fn k| * Real.exp (-(k : ℝ) / M)) := by
        have h1 := summable_exp_decay_complex hM0 (fun k => ((|a_fn k| : ℝ) : ℂ)) (B := 1 + (Q : ℝ))
          (fun k => by rw [Complex.norm_real, Real.norm_eq_abs, abs_abs]; exact ha_growth k)
        exact h1.norm.congr fun k => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_abs,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact continuous_tsum
        (fun k => continuous_const.mul (continuous_eC.comp (continuous_const.mul continuous_id)))
        hsum_norm hsum_bd
    have hK_cont : Continuous K :=
      continuous_sum_aux J' (fun j x => eC ((if sgn then -((A * j : ℕ) : ℝ) else ((A * j : ℕ) : ℝ)) * x))
        (fun _ _ => continuous_eC.comp (continuous_const.mul continuous_id))
    have hEgrh_pt (n : ℕ) (hn : n ∈ NSr) :
        (E_grh n) ^ 2 ≤ (wheelCoeff z B) ^ 2 * Real.exp 6 *
          ‖∫ x in (0 : ℝ)..1, (D x * K x) * eC (-(m' n : ℝ) * x)‖ ^ 2 := by
      have hm_cond : ∀ j ∈ J', A * j ≤ m' n := by
        intro j hj
        have hj_lt : j < j2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).2
        have hAp : A * (B * j + p0) < n := hAp_lt_n n hn j hj_lt
        have hbm := hBm'_eq n hn
        cases sgn
        · have := (hq_rel n hn j hj_lt).1; simp at this; exact this.1
        · simp only [↓reduceIte] at hbm
          have hBAj : B * (A * j) ≤ B * m' n := by
            rw [hbm]
            have : A * (B * j + p0) = B * (A * j) + A * p0 := by ring
            omega
          exact Nat.le_of_mul_le_mul_left hBAj hB
      have hfc := fourier_coeff_mul_kernel_stepA hM0 a_fn ha_growth A J' sgn (m' n) hm_cond
      have hnorm_eq :
          ‖∫ x in (0 : ℝ)..1, (D x * K x) * eC (-(m' n : ℝ) * x)‖ =
          |∑ j ∈ J', a_fn (if sgn then m' n + A * j else m' n - A * j) *
            Real.exp (-((if sgn then m' n + A * j else m' n - A * j : ℕ) : ℝ) / M)| := by
        rw [hfc]
        have hcast :
            (∑ j ∈ J', ((a_fn (if sgn then m' n + A * j else m' n - A * j) : ℝ) : ℂ) *
              Real.exp (-((if sgn then m' n + A * j else m' n - A * j : ℕ) : ℝ) / M)) =
            (((∑ j ∈ J', a_fn (if sgn then m' n + A * j else m' n - A * j) *
              Real.exp (-((if sgn then m' n + A * j else m' n - A * j : ℕ) : ℝ) / M)) : ℝ) : ℂ) := by
          push_cast; rfl
        rw [hcast, Complex.norm_real, Real.norm_eq_abs]
      have hexp_le : (Real.exp ((m' n : ℝ) / M)) ^ 2 ≤ Real.exp 6 := by
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        have := hm'_le_3M n hn
        have h1 : (m' n : ℝ) / M ≤ 3 := (div_le_iff₀ hM0).mpr (by linarith)
        push_cast; linarith
      dsimp only [E_grh]
      rw [hnorm_eq, mul_pow, mul_pow, sq_abs]
      have h1 : (wheelCoeff z B) ^ 2 * (Real.exp ((m' n : ℝ) / M)) ^ 2 ≤
          (wheelCoeff z B) ^ 2 * Real.exp 6 :=
        mul_le_mul_of_nonneg_left hexp_le (sq_nonneg _)
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    have hsum_img :
        (∑ n ∈ NSr, ‖∫ x in (0 : ℝ)..1, (D x * K x) * eC (-(m' n : ℝ) * x)‖ ^ 2) =
        ∑ m ∈ NSr.image m', ‖∫ x in (0 : ℝ)..1, (D x * K x) * eC (-(m : ℝ) * x)‖ ^ 2 :=
      (Finset.sum_image (f := fun m : ℕ => ‖∫ x in (0 : ℝ)..1, (D x * K x) * eC (-(m : ℝ) * x)‖ ^ 2)
        (fun x hx y hy h => hm'_inj (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) h)).symm
    have hint_bd := step2_grh_integral_le hC_grh hGRH_grid (B := B) (p0 := p0) (j1 := j1) (j2 := j2)
      (sgn := sgn) hA hVb_pos hM_ge3 (by linarith) hQ_half hQ_sq hJ'_card
    have hlogM_sq : (Real.log (3 * M)) ^ 2 ≤ (Real.log (3 * N)) ^ 2 := by
      have h1 : 0 ≤ Real.log (3 * M) := Real.log_nonneg (by linarith)
      exact pow_le_pow_left₀ h1 hlogM_le_N 2
    calc ∑ n ∈ NSr, (E_grh n) ^ 2
        ≤ ∑ n ∈ NSr, (wheelCoeff z B) ^ 2 * Real.exp 6 *
            ‖∫ x in (0 : ℝ)..1, (D x * K x) * eC (-(m' n : ℝ) * x)‖ ^ 2 :=
          Finset.sum_le_sum hEgrh_pt
      _ = (wheelCoeff z B) ^ 2 * Real.exp 6 *
            ∑ m ∈ NSr.image m', ‖∫ x in (0 : ℝ)..1, (D x * K x) * eC (-(m : ℝ) * x)‖ ^ 2 := by
          rw [← Finset.mul_sum, hsum_img]
      _ ≤ (wheelCoeff z B) ^ 2 * Real.exp 6 * ∫ x in (0 : ℝ)..1, ‖D x * K x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (bessel_unit_interval (fun x => D x * K x) (hD_cont.mul hK_cont) _)
            (by positivity)
      _ ≤ (wheelCoeff z B) ^ 2 * Real.exp 6 *
            (4 * (2 * C_grh + 640000) * (Vb : ℝ) * M * T * (Real.log (3 * M)) ^ 2) :=
          mul_le_mul_of_nonneg_left hint_bd (by positivity)
      _ ≤ (wheelCoeff z B) ^ 2 * Real.exp 6 *
            (4 * (2 * C_grh + 640000) * (Vb : ℝ) * M * T * (Real.log (3 * N)) ^ 2) := by
          gcongr
  -- Term 4 bound: ∑ n ∈ NSr, (E_blk n)^2 via coprime_count_vs_SqVAB
  have hterm4 : ∑ n ∈ NSr, (E_blk n) ^ 2 ≤
      (NSr.card : ℝ) * (8 * uAB A B * (Vb : ℝ) ^ 3) ^ 2 := by
    calc ∑ n ∈ NSr, (E_blk n) ^ 2
        ≤ ∑ _n ∈ NSr, (8 * uAB A B * (Vb : ℝ) ^ 3) ^ 2 := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hcopn : Nat.Coprime n (A * B) := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2.2
          have hbd := coprime_count_vs_SqVAB (z := z) (A := A) (B := B) (n := n) (r := r) (p0 := p0)
            (j1 := j1) (j2 := j2) (m' := m' n) (lo := lo) (hi := hi) (sgn := sgn)
            hA hB hcopAB hcopn hp0_lt hj12 hlen_j (hq_rel n hn)
          rw [← sq_abs (E_blk n)]
          exact pow_le_pow_left₀ (abs_nonneg _) hbd 2
      _ = (NSr.card : ℝ) * (8 * uAB A B * (Vb : ℝ) ^ 3) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
  -- Combine all 4 terms
  calc ∑ n ∈ NSr, (Rw sgn A B (Nat.floor h) f n - (hi - lo) / (B : ℝ) * uAB A B * Sq (VAB z A B) n) ^ 2
      ≤ ∑ n ∈ NSr, 4 * ((E_pp n) ^ 2 + (E_exp n) ^ 2 + (E_grh n) ^ 2 + (E_blk n) ^ 2) := by
        refine Finset.sum_le_sum fun n hn => ?_
        rw [hdecomp n hn]; exact sum_four_sq_le _ _ _ _
    _ = 4 * ((∑ n ∈ NSr, (E_pp n) ^ 2) + (∑ n ∈ NSr, (E_exp n) ^ 2) +
          (∑ n ∈ NSr, (E_grh n) ^ 2) + (∑ n ∈ NSr, (E_blk n) ^ 2)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ _ := by gcongr

set_option maxHeartbeats 800000 in
/-- Main Step 2 theorem: GRH short-interval wheel `L^2` bound over `NSset A B N`. -/
theorem step2_grh_wheel_l2
    (hGRH : ∀ (d : ℕ) [NeZero d] (ψ : DirichletCharacter ℂ d), ψ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → ψ.LFunction s = 0 → s.re = 1 / 2) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (A B z : ℕ) (N h lo hi : ℝ) (sgn lc rc : Bool),
      0 < A → 0 < B → Odd A → Odd B → Nat.Coprime A B →
      2 ≤ z →
      3 ≤ N →
      (Real.log (3 * N)) ^ 2 ≤ h / (B : ℝ) →
      (A : ℝ) * h ≤ Real.sqrt N →
      (VMod z B : ℝ) ^ 2 ≤ h / (B : ℝ) →
      0 ≤ lo → lo ≤ hi → hi ≤ h →
      let T := h / (B : ℝ)
      let f : ℕ → ℝ := fun p => if inInterval lo hi lc rc p then wheelWeight z B p else 0
      ∑ n ∈ NSset A B N,
        (Rw sgn A B (Nat.floor h) f n -
          (hi - lo) / (B : ℝ) * uAB A B * Sq (VAB z A B) n) ^ 2 ≤
        C * (VMod z B : ℝ) ^ 6 * uAB A B * N * T * (Real.log (3 * N)) ^ 2 := by
  obtain ⟨C_grh, hC_grh, hGRH_grid⟩ := KcDeviation.kc_deviation_grid_mean_square_under_grh hGRH
  let C : ℝ := 4 * (128 + 256 * (2 : ℝ) ^ 23 + Real.exp 6 * 4 * (2 * C_grh + 640000) + 64 * (2 : ℝ) ^ 23)
  refine ⟨C, by positivity, ?_⟩
  intro A B z N h lo hi sgn lc rc hA hB _hAodd hBodd hcopAB hz hN hT_log hAh hVb_sq hlo hlohi hhi
  intro T f
  set Vb := VMod z B
  have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hAR : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hVb_pos : 0 < Vb := VMod_pos z B
  have hVbR : (0 : ℝ) < (Vb : ℝ) := by exact_mod_cast hVb_pos
  have hVb1 : (1 : ℝ) ≤ (Vb : ℝ) := by exact_mod_cast hVb_pos
  have hN0 : 0 < N := by linarith
  have hlog3N_ge2 : 2 ≤ Real.log (3 * N) := log_three_N_ge_two hN
  have hT_ge4 : 4 ≤ T := by dsimp only [T]; nlinarith
  have hT_pos : 0 < T := by linarith
  have hh_pos : 0 < h := by
    have : 4 * (B : ℝ) ≤ h := (le_div_iff₀ hBR).mp hT_ge4
    linarith
  have hu_pos : 0 < uAB A B := by unfold uAB; positivity
  -- Partition NSset A B N by n % B ∈ U_B = (range B).filter (·.Coprime B)
  let UB := (Finset.range B).filter (fun r => Nat.Coprime r B)
  have hUB_card : (UB.card : ℝ) = (B.totient : ℝ) := by
    have h1 : UB.card = B.totient := by
      rw [Nat.totient_eq_card_coprime]
      refine Finset.card_bij (fun a _ => a) ?_ ?_ ?_
      · intro a ha; simp only [UB, Finset.mem_filter, Finset.mem_range] at ha ⊢; exact ⟨ha.1, ha.2.symm⟩
      · intro _ _ _ _ h; exact h
      · intro a ha; simp only [UB, Finset.mem_filter, Finset.mem_range] at ha ⊢; exact ⟨a, ⟨ha.1, ha.2.symm⟩, rfl⟩
    exact_mod_cast h1
  have hmaps : ∀ n ∈ NSset A B N, n % B ∈ UB := by
    intro n hn
    have hcopn : Nat.Coprime n (A * B) := (Finset.mem_filter.mp hn).2.2
    have hcopB : Nat.Coprime n B := (Nat.coprime_mul_iff_right.mp hcopn).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hB), ?_⟩
    exact (coprime_mod_iff n B).mpr hcopB
  have hsum_part :
      (∑ n ∈ NSset A B N, (Rw sgn A B (Nat.floor h) f n - (hi - lo) / (B : ℝ) * uAB A B * Sq (VAB z A B) n) ^ 2) =
      ∑ r ∈ UB, ∑ n ∈ (NSset A B N).filter (fun n => n % B = r),
        (Rw sgn A B (Nat.floor h) f n - (hi - lo) / (B : ℝ) * uAB A B * Sq (VAB z A B) n) ^ 2 :=
    (Finset.sum_fiberwise_of_maps_to hmaps _).symm
  have hcard_part : (∑ r ∈ UB, (((NSset A B N).filter (fun n => n % B = r)).card : ℝ)) =
      ((NSset A B N).card : ℝ) := by
    have h1 : (∑ r ∈ UB, ((NSset A B N).filter (fun n => n % B = r)).card) = (NSset A B N).card := by
      simpa using Finset.sum_fiberwise_of_maps_to hmaps (fun _ => (1 : ℕ))
    exact_mod_cast h1
  rw [hsum_part]
  -- Apply step2_class_l2_le to each r ∈ UB
  have hsum_r := Finset.sum_le_sum fun r (hr : r ∈ UB) =>
    step2_class_l2_le hC_grh hGRH_grid (z := z) (r := r) (sgn := sgn) (lc := lc) (rc := rc)
      hA hB hBodd hcopAB hz (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)
      hN hT_log hAh hVb_sq hlo hlohi hhi
  -- Common algebraic identities for summing over r ∈ UB
  have hphiB_wc2 : (B.totient : ℝ) * (wheelCoeff z B) ^ 2 ≤ (B : ℝ) * uAB A B * (Vb : ℝ) ^ 2 := by
    have hBtot_pos : (0 : ℝ) < (B.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hB
    have hVb_tot : (1 : ℝ) ≤ (Vb.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hVb_pos
    have hVr : (Vb : ℝ) / (Vb.totient : ℝ) ≤ (Vb : ℝ) := div_le_self hVbR.le hVb_tot
    have hBu := B_div_totient_le_uAB hA hB hcopAB
    have heq : (B.totient : ℝ) * (wheelCoeff z B) ^ 2 =
        (B : ℝ) * ((B : ℝ) / (B.totient : ℝ)) * ((Vb : ℝ) / (Vb.totient : ℝ)) ^ 2 := by
      unfold wheelCoeff; dsimp only [Vb]; field_simp [hBtot_pos.ne']
    rw [heq]
    gcongr
  have hNS_card : ((NSset A B N).card : ℝ) ≤ (2 : ℝ) ^ 23 * (N / uAB A B) := by
    have hAB_le : ((A * B : ℕ) : ℝ) ≤ Real.sqrt N := by
      have hBh : (B : ℝ) ≤ h := by
        have : 4 * (B : ℝ) ≤ h := (le_div_iff₀ hBR).mp hT_ge4
        linarith
      rw [Nat.cast_mul]
      exact (mul_le_mul_of_nonneg_left hBh hAR.le).trans hAh
    have hM1 : 1 ≤ Nat.floor (2 * N) := Nat.le_floor (by norm_num; linarith)
    have hM_ge : N ^ 3 ≤ (Nat.floor (2 * N) : ℝ) ^ 4 := by
      have hN_le : N ≤ (Nat.floor (2 * N) : ℝ) := by
        have hlt := Nat.lt_floor_add_one (2 * N)
        linarith
      have hN3_le4 : N ^ 3 ≤ N ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      exact hN3_le4.trans (pow_le_pow_left₀ hN0.le hN_le 4)
    have h1 := card_Icc_coprime_le hN (Nat.mul_pos hA hB) hAB_le hM1 hM_ge
    have hsub : NSset A B N ⊆ (Finset.Icc 1 (Nat.floor (2 * N))).filter
        (fun n => Nat.Coprime n (A * B)) := by
      intro n hn
      simp only [NSset, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      exact ⟨⟨by omega, hn.1.2⟩, hn.2.2⟩
    have hc : ((NSset A B N).card : ℝ) ≤ (((Finset.Icc 1 (Nat.floor (2 * N))).filter
        (fun n => Nat.Coprime n (A * B))).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    refine hc.trans (h1.trans ?_)
    change (2 : ℝ) ^ 21 * (Nat.floor (2 * N) : ℝ) / uAB A B ≤ (2 : ℝ) ^ 23 * (N / uAB A B)
    have hfl : (Nat.floor (2 * N) : ℝ) ≤ 2 * N := Nat.floor_le (by linarith)
    have hr : (2 : ℝ) ^ 21 * (Nat.floor (2 * N) : ℝ) / uAB A B ≤ (2 : ℝ) ^ 21 * (2 * N) / uAB A B := by
      gcongr
    have h23 : (2 : ℝ) ^ 21 * (2 * N) / uAB A B ≤ (2 : ℝ) ^ 23 * (N / uAB A B) := by
      have : (2 : ℝ) ^ 21 * (2 * N) / uAB A B = (2 : ℝ) ^ 22 * (N / uAB A B) := by ring
      rw [this]
      have hnn : 0 ≤ N / uAB A B := by positivity
      linarith
    exact hr.trans h23
  -- Bound each of the 4 summed pieces
  have hVb_p2_le6 : (Vb : ℝ) ^ 2 ≤ (Vb : ℝ) ^ 6 := pow_le_pow_right₀ hVb1 (by norm_num)
  have hVb_p3_le6 : (Vb : ℝ) ^ 3 ≤ (Vb : ℝ) ^ 6 := pow_le_pow_right₀ hVb1 (by norm_num)
  have hVb_p4_le6 : (Vb : ℝ) ^ 4 ≤ (Vb : ℝ) ^ 6 := pow_le_pow_right₀ hVb1 (by norm_num)
  -- Piece 1: φ(B) * (wheelCoeff z B)^2 * (log 3N)^2 * (64 * T^2 * √(3N/B))
  have hp1 : (B.totient : ℝ) * ((wheelCoeff z B) ^ 2 * (Real.log (3 * N)) ^ 2 *
      (64 * T ^ 2 * Real.sqrt (3 * N / (B : ℝ)))) ≤
      128 * (Vb : ℝ) ^ 6 * uAB A B * N * T * (Real.log (3 * N)) ^ 2 := by
    have hBT_sqrt : (B : ℝ) * T * Real.sqrt (3 * N / (B : ℝ)) ≤ 2 * N := by
      have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
      have hh_le : h ≤ Real.sqrt N := by nlinarith
      have hsq : ((B : ℝ) * T * Real.sqrt (3 * N / (B : ℝ))) ^ 2 ≤ (2 * N) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
        have hBT : (B : ℝ) * T = h := by dsimp only [T]; field_simp [hBR.ne']
        have hlhs : ((B : ℝ) ^ 2 * T ^ 2) * (3 * N / (B : ℝ)) = 3 * N * (h ^ 2 / (B : ℝ)) := by
          have : (B : ℝ) ^ 2 * T ^ 2 = h ^ 2 := by rw [← mul_pow, hBT]
          rw [this]; ring
        rw [hlhs]
        have hh2_le : h ^ 2 / (B : ℝ) ≤ N := by
          have h1 : h ^ 2 ≤ N := by
            have := pow_le_pow_left₀ hh_pos.le hh_le 2
            rwa [Real.sq_sqrt hN0.le] at this
          exact (div_le_self (sq_nonneg h) (by exact_mod_cast hB)).trans h1
        nlinarith
      nlinarith [Real.sqrt_nonneg (3 * N / (B : ℝ))]
    calc (B.totient : ℝ) * ((wheelCoeff z B) ^ 2 * (Real.log (3 * N)) ^ 2 *
            (64 * T ^ 2 * Real.sqrt (3 * N / (B : ℝ))))
        = ((B.totient : ℝ) * (wheelCoeff z B) ^ 2) * (Real.log (3 * N)) ^ 2 *
            (64 * T ^ 2 * Real.sqrt (3 * N / (B : ℝ))) := by ring
      _ ≤ ((B : ℝ) * uAB A B * (Vb : ℝ) ^ 2) * (Real.log (3 * N)) ^ 2 *
            (64 * T ^ 2 * Real.sqrt (3 * N / (B : ℝ))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hphiB_wc2 (by positivity)) (by positivity)
      _ = 64 * (Vb : ℝ) ^ 2 * uAB A B * ((B : ℝ) * T * Real.sqrt (3 * N / (B : ℝ))) * T *
            (Real.log (3 * N)) ^ 2 := by ring
      _ ≤ 64 * (Vb : ℝ) ^ 6 * uAB A B * (2 * N) * T * (Real.log (3 * N)) ^ 2 := by gcongr
      _ = 128 * (Vb : ℝ) ^ 6 * uAB A B * N * T * (Real.log (3 * N)) ^ 2 := by ring
  -- Piece 2: |NS| * (16 * uAB * Vb^2 * T * log(3N) * (A*h / N))^2
  have hp2 : ((NSset A B N).card : ℝ) *
      (16 * uAB A B * (Vb : ℝ) ^ 2 * T * Real.log (3 * N) * ((A : ℝ) * h / N)) ^ 2 ≤
      256 * (2 : ℝ) ^ 23 * (Vb : ℝ) ^ 6 * uAB A B * N * T * (Real.log (3 * N)) ^ 2 := by
    have hAh2_le : ((A : ℝ) * h) ^ 2 ≤ N := by
      have := pow_le_pow_left₀ (mul_nonneg hAR.le hh_pos.le) hAh 2
      rwa [Real.sq_sqrt hN0.le] at this
    have hT_le_N : T ≤ N := by
      have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
      have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
      have hh_le_N : h ≤ N := by
        have hsqrtN : Real.sqrt N ≤ N := by rw [Real.sqrt_le_iff]; exact ⟨hN0.le, by nlinarith⟩
        nlinarith
      exact (div_le_self (by linarith) hB1).trans hh_le_N
    calc ((NSset A B N).card : ℝ) *
          (16 * uAB A B * (Vb : ℝ) ^ 2 * T * Real.log (3 * N) * ((A : ℝ) * h / N)) ^ 2
        ≤ ((2 : ℝ) ^ 23 * (N / uAB A B)) *
          (16 * uAB A B * (Vb : ℝ) ^ 2 * T * Real.log (3 * N) * ((A : ℝ) * h / N)) ^ 2 :=
          mul_le_mul_of_nonneg_right hNS_card (sq_nonneg _)
      _ = 256 * (2 : ℝ) ^ 23 * (Vb : ℝ) ^ 4 * uAB A B * (T * T) * (((A : ℝ) * h) ^ 2 / N) *
            (Real.log (3 * N)) ^ 2 := by
          field_simp [hu_pos.ne', hN0.ne']; ring
      _ ≤ 256 * (2 : ℝ) ^ 23 * (Vb : ℝ) ^ 6 * uAB A B * (N * T) * (N / N) *
            (Real.log (3 * N)) ^ 2 := by gcongr
      _ = 256 * (2 : ℝ) ^ 23 * (Vb : ℝ) ^ 6 * uAB A B * N * T * (Real.log (3 * N)) ^ 2 := by
          rw [div_self hN0.ne', mul_one]; ring
  -- Piece 3: φ(B) * (wheelCoeff z B)^2 * exp 6 * (4 * (2*C_grh + 640000) * Vb * (N/B) * T * (log 3N)^2)
  have hp3 : (B.totient : ℝ) * ((wheelCoeff z B) ^ 2 * Real.exp 6 *
      (4 * (2 * C_grh + 640000) * (Vb : ℝ) * (N / (B : ℝ)) * T * (Real.log (3 * N)) ^ 2)) ≤
      Real.exp 6 * 4 * (2 * C_grh + 640000) * (Vb : ℝ) ^ 6 * uAB A B * N * T * (Real.log (3 * N)) ^ 2 := by
    calc (B.totient : ℝ) * ((wheelCoeff z B) ^ 2 * Real.exp 6 *
          (4 * (2 * C_grh + 640000) * (Vb : ℝ) * (N / (B : ℝ)) * T * (Real.log (3 * N)) ^ 2))
        = ((B.totient : ℝ) * (wheelCoeff z B) ^ 2) * Real.exp 6 *
            (4 * (2 * C_grh + 640000) * (Vb : ℝ) * (N / (B : ℝ)) * T * (Real.log (3 * N)) ^ 2) := by ring
      _ ≤ ((B : ℝ) * uAB A B * (Vb : ℝ) ^ 2) * Real.exp 6 *
            (4 * (2 * C_grh + 640000) * (Vb : ℝ) * (N / (B : ℝ)) * T * (Real.log (3 * N)) ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hphiB_wc2 (by positivity)) (by positivity)
      _ = Real.exp 6 * 4 * (2 * C_grh + 640000) * (Vb : ℝ) ^ 3 * uAB A B * N * T *
            (Real.log (3 * N)) ^ 2 := by field_simp [hBR.ne']
      _ ≤ Real.exp 6 * 4 * (2 * C_grh + 640000) * (Vb : ℝ) ^ 6 * uAB A B * N * T *
            (Real.log (3 * N)) ^ 2 := by gcongr
  -- Piece 4: |NS| * (8 * uAB * Vb^3)^2
  have hp4 : ((NSset A B N).card : ℝ) * (8 * uAB A B * (Vb : ℝ) ^ 3) ^ 2 ≤
      64 * (2 : ℝ) ^ 23 * (Vb : ℝ) ^ 6 * uAB A B * N * T * (Real.log (3 * N)) ^ 2 := by
    have hTL : 1 ≤ T * (Real.log (3 * N)) ^ 2 := by nlinarith
    calc ((NSset A B N).card : ℝ) * (8 * uAB A B * (Vb : ℝ) ^ 3) ^ 2
        ≤ ((2 : ℝ) ^ 23 * (N / uAB A B)) * (8 * uAB A B * (Vb : ℝ) ^ 3) ^ 2 :=
          mul_le_mul_of_nonneg_right hNS_card (sq_nonneg _)
      _ = 64 * (2 : ℝ) ^ 23 * (Vb : ℝ) ^ 6 * uAB A B * N * 1 := by
          field_simp [hu_pos.ne']; ring
      _ ≤ 64 * (2 : ℝ) ^ 23 * (Vb : ℝ) ^ 6 * uAB A B * N * (T * (Real.log (3 * N)) ^ 2) := by gcongr
      _ = 64 * (2 : ℝ) ^ 23 * (Vb : ℝ) ^ 6 * uAB A B * N * T * (Real.log (3 * N)) ^ 2 := by ring
  -- Sum the 4 pieces over r ∈ UB
  calc ∑ r ∈ UB, ∑ n ∈ (NSset A B N).filter (fun n => n % B = r),
          (Rw sgn A B (Nat.floor h) f n - (hi - lo) / (B : ℝ) * uAB A B * Sq (VAB z A B) n) ^ 2
      ≤ ∑ r ∈ UB, 4 * ((wheelCoeff z B) ^ 2 * (Real.log (3 * N)) ^ 2 * (64 * T ^ 2 * Real.sqrt (3 * N / (B : ℝ))) +
          (((NSset A B N).filter (fun n => n % B = r)).card : ℝ) *
            (16 * uAB A B * (Vb : ℝ) ^ 2 * T * Real.log (3 * N) * ((A : ℝ) * h / N)) ^ 2 +
          (wheelCoeff z B) ^ 2 * Real.exp 6 *
            (4 * (2 * C_grh + 640000) * (Vb : ℝ) * (N / (B : ℝ)) * T * (Real.log (3 * N)) ^ 2) +
          (((NSset A B N).filter (fun n => n % B = r)).card : ℝ) *
            (8 * uAB A B * (Vb : ℝ) ^ 3) ^ 2) := hsum_r
    _ = 4 * ((B.totient : ℝ) * ((wheelCoeff z B) ^ 2 * (Real.log (3 * N)) ^ 2 *
              (64 * T ^ 2 * Real.sqrt (3 * N / (B : ℝ)))) +
          ((NSset A B N).card : ℝ) *
              (16 * uAB A B * (Vb : ℝ) ^ 2 * T * Real.log (3 * N) * ((A : ℝ) * h / N)) ^ 2 +
          (B.totient : ℝ) * ((wheelCoeff z B) ^ 2 * Real.exp 6 *
              (4 * (2 * C_grh + 640000) * (Vb : ℝ) * (N / (B : ℝ)) * T * (Real.log (3 * N)) ^ 2)) +
          ((NSset A B N).card : ℝ) * (8 * uAB A B * (Vb : ℝ) ^ 3) ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul, hUB_card,
          ← Finset.sum_mul, ← Finset.sum_mul, hcard_part]
    _ ≤ 4 * (128 * (Vb : ℝ) ^ 6 * uAB A B * N * T * (Real.log (3 * N)) ^ 2 +
          256 * (2 : ℝ) ^ 23 * (Vb : ℝ) ^ 6 * uAB A B * N * T * (Real.log (3 * N)) ^ 2 +
          Real.exp 6 * 4 * (2 * C_grh + 640000) * (Vb : ℝ) ^ 6 * uAB A B * N * T * (Real.log (3 * N)) ^ 2 +
          64 * (2 : ℝ) ^ 23 * (Vb : ℝ) ^ 6 * uAB A B * N * T * (Real.log (3 * N)) ^ 2) := by gcongr
    _ = C * (Vb : ℝ) ^ 6 * uAB A B * N * T * (Real.log (3 * N)) ^ 2 := by dsimp only [C]; ring

end
end KcDeviationSpcV2
