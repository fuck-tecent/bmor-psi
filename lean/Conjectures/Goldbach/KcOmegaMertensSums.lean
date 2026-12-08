import Mathlib
import Main
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.KcOmegaMertensSums.Helpers

open Finset Filter MeasureTheory
open scoped BigOperators Interval Classical


namespace KcOMS
noncomputable section
open scoped BigOperators
open Classical

lemma helper_ineq1_upper {r : ℕ} {σ0 C0 x : ℝ} {b : ℤ}
    (hσ0 : 0 < σ0) (hσ1 : σ0 ≤ 1 / 5) (hC0 : 1 ≤ C0)
    (hx : X0Const r σ0 C0 ≤ x) (hb0 : b ≠ 0) (hbx : (b.natAbs : ℝ) ≤ x)
    (hvr : varpiDef b ≤ r) (hr'1 : 1 ≤ r - varpiDef b) :
    let L2 := Real.log (Real.log x)
    let varpi := varpiDef b
    let r' := r - varpi
    let main := (1 / (2 : ℝ) ^ varpi) * L2 ^ r' / (r'.factorial : ℝ)
    let err := KConst r σ0 C0 * L2 ^ (r' - 1) * Real.log L2
    MrDef r b (Finset.range (⌊x⌋₊ + 1)) ≤ main + err / 4 := by
  intro L2 varpi r' main err
  let L := Real.log x
  let N := ⌊x⌋₊
  let Pall := (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ Odd p ∧ ¬ ((p : ℤ) ∣ b))
  let P2 := insert 2 Pall
  let validD' : ℕ → Prop := fun d' => ArithmeticFunction.cardFactors d' = r' ∧ ∀ p ∈ d'.primeFactors, p ∈ P2
  obtain ⟨hxpos, hx_e100, hx_1000, _, hL_ge, hL_1000, hL_pos,
    hL2_ge, hL2_e10, hL2_100, hL2_pos, hlogL2_10, hlogL2_pos, hlogL2_le, hAc_log, hAc_100, hlogL2_2000⟩ :=
    scale_facts (r := r) hσ0 hσ1 hC0 hx
  have hr'0 : r' ≠ 0 := by omega
  have hPall_pr : ∀ p ∈ Pall, Nat.Prime p := fun p hp => (Finset.mem_filter.mp hp).2.1
  have hP2_pr : ∀ p ∈ P2, Nat.Prime p := fun p hp =>
    (Finset.mem_insert.mp hp).elim (fun h => h ▸ Nat.prime_two) (fun h => hPall_pr p h)
  have hPall_sum : |(∑ p ∈ Pall, (1 : ℝ) / (p : ℝ)) - L2| ≤ Real.log L2 + 1610 := by
    have h1 := helper_Pall_Py_sum hb0 hx_e100 hbx x (by linarith) le_rfl
    have hPall_eq : Pall.filter (fun p => p ≤ ⌊x⌋₊) = Pall := by
      ext p; simp only [Finset.mem_filter, Pall, Finset.mem_Icc, N]; tauto
    rwa [hPall_eq] at h1
  have hP2_sum : ∑ p ∈ P2, (1 : ℝ) / (p : ℝ) ≤ 2 * L2 := by
    have h2 : ∑ p ∈ P2, (1 : ℝ) / (p : ℝ) ≤ (1 / 2 : ℝ) + ∑ p ∈ Pall, (1 : ℝ) / (p : ℝ) := by
      dsimp only [P2]
      by_cases h2m : 2 ∈ Pall
      · rw [Finset.insert_eq_of_mem h2m]; linarith
      · rw [Finset.sum_insert h2m]; norm_num
    have h3 := (abs_le.mp hPall_sum).2
    have h4 : Real.log L2 + 1611 ≤ L2 := by linarith
    linarith
  have herr_bud := helper_err_budget (r := r) (r' := r') (by omega) hσ0 hσ1 hC0 hL2_pos hlogL2_pos
  have h1v : (1 / (2 : ℝ) ^ varpi) ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  have hAc1 : (1 : ℝ) ≤ AcConst r C0 + 1 := by linarith [AcConst_pos r hC0]
  have hr1 : (1 : ℝ) ≤ ((r + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ r + 2 by omega)
  have hr3 : (1 : ℝ) ≤ ((r + 2 : ℕ) : ℝ) ^ 3 := one_le_pow₀ hr1
  have hr'le : (r' : ℝ) ≤ ((r + 2 : ℕ) : ℝ) := by exact_mod_cast (show r' ≤ r + 2 by omega)
  have hrr3 : (r' : ℝ) ≤ ((r + 2 : ℕ) : ℝ) ^ 3 := hr'le.trans (le_self_pow₀ hr1 (by norm_num))
  have h2le1 : (2 : ℝ) ^ (r' - 1) ≤ (2 : ℝ) ^ (2 * r' + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2le2 : (2 : ℝ) ^ (2 * r') ≤ (2 : ℝ) ^ (2 * r' + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have herr_nn : 0 ≤ err := by dsimp [err]; have := KConst_pos r hσ0 hσ1 hC0; positivity
  have hred := helper_Mr_reduce_le hvr hr'1 (Finset.range (N + 1)) le_rfl
  obtain ⟨hbad_err, hrho_err⟩ := helper_bad_and_rho_err (N := N) hr'1 hP2_pr (Finset.mem_insert_self 2 Pall) (by linarith) hP2_sum
  have hsplit : ∑ d' ∈ (Finset.range (N + 1)).filter (fun d' : ℕ => 2 ^ varpi * d' ∈ Finset.range (N + 1) ∧ validD' d'),
      rhoFn d' / (d' : ℝ) ≤
      (∑ d' ∈ (Finset.range (N + 1)).filter (fun d' => validD' d' ∧ (¬ Squarefree d' ∨ 2 ∣ d')), rhoFn d' / (d' : ℝ)) +
      (∑ d' ∈ (Finset.range (N + 1)).filter validD', (rhoFn d' - 1) / (d' : ℝ)) +
      (∑ d' ∈ (Finset.range (N + 1)).filter (fun d' => validD' d' ∧ Squarefree d' ∧ ¬ 2 ∣ d'), (1 : ℝ) / (d' : ℝ)) := by
    have hsub : (Finset.range (N + 1)).filter (fun d' : ℕ => 2 ^ varpi * d' ∈ Finset.range (N + 1) ∧ validD' d') ⊆
        (Finset.range (N + 1)).filter validD' := fun d' hd' =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd').1, (Finset.mem_filter.mp hd').2.2⟩
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun d' : ℕ => rhoFn d' / (d' : ℝ)) hsub
      (fun d' _ _ => div_nonneg (by linarith [rhoFn_ge_one d']) (Nat.cast_nonneg d'))
    rw [← Finset.sum_filter_add_sum_filter_not ((Finset.range (N + 1)).filter validD') (fun d' => ¬ Squarefree d' ∨ 2 ∣ d')] at h1
    have hf1 : ((Finset.range (N + 1)).filter validD').filter (fun d' => ¬ Squarefree d' ∨ 2 ∣ d') =
        (Finset.range (N + 1)).filter (fun d' => validD' d' ∧ (¬ Squarefree d' ∨ 2 ∣ d')) := by ext d'; simp only [Finset.mem_filter, and_assoc]
    have hf2 : ((Finset.range (N + 1)).filter validD').filter (fun d' => ¬ (¬ Squarefree d' ∨ 2 ∣ d')) =
        (Finset.range (N + 1)).filter (fun d' => validD' d' ∧ Squarefree d' ∧ ¬ 2 ∣ d') := by
      ext d'; simp only [Finset.mem_filter, not_or, not_not, and_assoc]
    rw [hf1, hf2] at h1
    have hgood : ∑ d' ∈ (Finset.range (N + 1)).filter (fun d' => validD' d' ∧ Squarefree d' ∧ ¬ 2 ∣ d'),
        rhoFn d' / (d' : ℝ) ≤
        (∑ d' ∈ (Finset.range (N + 1)).filter validD', (rhoFn d' - 1) / (d' : ℝ)) +
        (∑ d' ∈ (Finset.range (N + 1)).filter (fun d' => validD' d' ∧ Squarefree d' ∧ ¬ 2 ∣ d'), (1 : ℝ) / (d' : ℝ)) := by
      have heq : ∀ d', rhoFn d' / (d' : ℝ) = (rhoFn d' - 1) / (d' : ℝ) + (1 : ℝ) / (d' : ℝ) := fun d' => by ring
      simp_rw [heq, Finset.sum_add_distrib]
      have hsub' : (Finset.range (N + 1)).filter (fun d' => validD' d' ∧ Squarefree d' ∧ ¬ 2 ∣ d') ⊆
          (Finset.range (N + 1)).filter validD' := fun d' hd' =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd').1, (Finset.mem_filter.mp hd').2.1⟩
      have hs' := Finset.sum_le_sum_of_subset_of_nonneg (f := fun d' : ℕ => (rhoFn d' - 1) / (d' : ℝ)) hsub'
        (fun d' _ _ => div_nonneg (by linarith [rhoFn_ge_one d']) (Nat.cast_nonneg d'))
      linarith
    linarith
  have hsq_u := helper_sqfree_upper (r' := r') (N := N) (Pall := Pall) (fun _ => True)
  simp only [Finset.filter_true, and_true] at hsq_u
  have helem_u : elemSym r' Pall ≤ L2 ^ r' / (r'.factorial : ℝ) +
      (r' : ℝ) * (2 * L2) ^ (r' - 1) * (Real.log L2 + 1612) := by
    have hAM : L2 + (Real.log L2 + 1610) ≤ 2 * L2 := by linarith
    have ha := elemSym_approx_pow r' Pall hPall_pr L2 (Real.log L2 + 1610) (2 * L2)
      hL2_pos.le (by positivity) (by linarith) hPall_sum hAM
    rw [ite_eq_right hr'0] at ha; linarith [(abs_le.mp ha).2]
  have herr_comb : 4 * (2 : ℝ) ^ (2 * r') * L2 ^ (r' - 1) + 6 * (2 : ℝ) ^ (2 * r') * L2 ^ (r' - 1) +
      (r' : ℝ) * (2 * L2) ^ (r' - 1) * (Real.log L2 + 1612) ≤ err / 4 := by
    have hAc1_nn : 0 ≤ AcConst r C0 + 1 := by linarith
    have hL2p_nn : 0 ≤ L2 ^ (r' - 1) := pow_nonneg hL2_pos.le _
    have h2p_nn : 0 ≤ (2 : ℝ) ^ (2 * r' + 2) := by positivity
    have hr3_nn : 0 ≤ ((r + 2 : ℕ) : ℝ) ^ 3 := by positivity
    have h1 : 10 * (2 : ℝ) ^ (2 * r') ≤ 10 * (2 : ℝ) ^ (2 * r' + 2) * ((r + 2 : ℕ) : ℝ) ^ 3 * (AcConst r C0 + 1) := by
      have hmul1 : (1 : ℝ) ≤ ((r + 2 : ℕ) : ℝ) ^ 3 * (AcConst r C0 + 1) := by nlinarith
      have hmul2 := mul_le_mul h2le2 hmul1 (by norm_num) h2p_nn
      linarith
    have h2 : (r' : ℝ) * (2 : ℝ) ^ (r' - 1) * 2000 ≤
        2000 * (2 : ℝ) ^ (2 * r' + 2) * ((r + 2 : ℕ) : ℝ) ^ 3 * (AcConst r C0 + 1) := by
      have hm := mul_le_mul hrr3 h2le1 (by positivity) hr3_nn
      have hm2 := le_mul_of_one_le_right (mul_nonneg hr3_nn h2p_nn) hAc1
      linarith
    have h1612 : Real.log L2 + 1612 ≤ 2000 * Real.log L2 := by linarith
    have hA : 10 * (2 : ℝ) ^ (2 * r') * L2 ^ (r' - 1) ≤
        10 * (2 : ℝ) ^ (2 * r' + 2) * ((r + 2 : ℕ) : ℝ) ^ 3 * (AcConst r C0 + 1) * L2 ^ (r' - 1) * Real.log L2 := by
      have hm := mul_le_mul_of_nonneg_right h1 hL2p_nn
      have hposA : 0 ≤ 10 * (2 : ℝ) ^ (2 * r' + 2) * ((r + 2 : ℕ) : ℝ) ^ 3 * (AcConst r C0 + 1) * L2 ^ (r' - 1) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h2p_nn) hr3_nn) hAc1_nn) hL2p_nn
      have hm2 := le_mul_of_one_le_right hposA (by linarith : (1 : ℝ) ≤ Real.log L2)
      linarith
    have hB : (r' : ℝ) * (2 * L2) ^ (r' - 1) * (Real.log L2 + 1612) ≤
        2000 * (2 : ℝ) ^ (2 * r' + 2) * ((r + 2 : ℕ) : ℝ) ^ 3 * (AcConst r C0 + 1) * L2 ^ (r' - 1) * Real.log L2 := by
      rw [mul_pow]
      have hm1 := mul_le_mul_of_nonneg_left h1612 (show 0 ≤ (r' : ℝ) * (2 : ℝ) ^ (r' - 1) * L2 ^ (r' - 1) by positivity)
      have hm2 := mul_le_mul_of_nonneg_right h2 (mul_nonneg (pow_nonneg hL2_pos.le (r' - 1)) hlogL2_pos.le)
      linarith
    dsimp [err] at herr_bud ⊢; linarith
  unfold elemSym at helem_u
  have hbad_err' : ∑ d' ∈ (Finset.range (N + 1)).filter (fun d' => validD' d' ∧ (¬ Squarefree d' ∨ 2 ∣ d')),
      rhoFn d' / (d' : ℝ) ≤ 4 * (2 : ℝ) ^ (2 * r') * L2 ^ (r' - 1) := hbad_err
  have hrho_err' : ∑ d' ∈ (Finset.range (N + 1)).filter validD', (rhoFn d' - 1) / (d' : ℝ) ≤
      6 * (2 : ℝ) ^ (2 * r') * L2 ^ (r' - 1) := hrho_err
  have hsq_u' : ∑ d' ∈ (Finset.range (N + 1)).filter (fun d' => validD' d' ∧ Squarefree d' ∧ ¬ 2 ∣ d'), (1 : ℝ) / (d' : ℝ) ≤
      ∑ A ∈ Pall.powersetCard r', ∏ p ∈ A, (1 : ℝ) / (p : ℝ) := hsq_u
  have hsum_bd : ∑ d' ∈ (Finset.range (N + 1)).filter (fun d' : ℕ => 2 ^ varpi * d' ∈ Finset.range (N + 1) ∧ validD' d'),
      rhoFn d' / (d' : ℝ) ≤ L2 ^ r' / (r'.factorial : ℝ) + err / 4 := by
    linarith only [hsplit, hbad_err', hrho_err', hsq_u', helem_u, herr_comb]
  have htot := hred.trans (mul_le_mul_of_nonneg_left hsum_bd (by positivity))
  have he1 : (1 / (2 : ℝ) ^ varpi) * (err / 4) ≤ err / 4 := mul_le_of_le_one_left (by positivity) h1v
  dsimp [main]
  linarith [htot, he1, show (1 / (2 : ℝ) ^ varpi) * (L2 ^ r' / (r'.factorial : ℝ) + err / 4) =
    (1 / (2 : ℝ) ^ varpi) * L2 ^ r' / (r'.factorial : ℝ) + (1 / (2 : ℝ) ^ varpi) * (err / 4) by ring]

lemma helper_ineq1_lower {r : ℕ} {σ0 C0 x : ℝ} {b : ℤ}
    (hσ0 : 0 < σ0) (hσ1 : σ0 ≤ 1 / 5) (hC0 : 1 ≤ C0)
    (hx : X0Const r σ0 C0 ≤ x) (hb0 : b ≠ 0) (hbx : (b.natAbs : ℝ) ≤ x)
    (hvr : varpiDef b ≤ r) (hr'1 : 1 ≤ r - varpiDef b) :
    let L2 := Real.log (Real.log x)
    let varpi := varpiDef b
    let r' := r - varpi
    let main := (1 / (2 : ℝ) ^ varpi) * L2 ^ r' / (r'.factorial : ℝ)
    let err := KConst r σ0 C0 * L2 ^ (r' - 1) * Real.log L2
    main - err / 4 ≤ MrDef r b (Finset.range (⌊x⌋₊ + 1)) := by
  intro L2 varpi r' main err
  let L := Real.log x
  let N := ⌊x⌋₊
  let Pall := (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ Odd p ∧ ¬ ((p : ℤ) ∣ b))
  obtain ⟨hxpos, hx_e100, hx_1000, _, hL_ge, hL_1000, hL_pos,
    hL2_ge, hL2_e10, hL2_100, hL2_pos, hlogL2_10, hlogL2_pos, hlogL2_le, hAc_log, hAc_100, hlogL2_2000⟩ :=
    scale_facts (r := r) hσ0 hσ1 hC0 hx
  have hr'0 : r' ≠ 0 := by omega
  have hPall_pr : ∀ p ∈ Pall, Nat.Prime p := fun p hp => (Finset.mem_filter.mp hp).2.1
  have herr_bud := helper_err_budget (r := r) (r' := r') (by omega) hσ0 hσ1 hC0 hL2_pos hlogL2_pos
  have h1v : (1 / (2 : ℝ) ^ varpi) ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  have hr1 : (1 : ℝ) ≤ ((r + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ r + 2 by omega)
  have hr'le : (r' : ℝ) ≤ ((r + 2 : ℕ) : ℝ) := by exact_mod_cast (show r' ≤ r + 2 by omega)
  have hrr3 : (r' : ℝ) ≤ ((r + 2 : ℕ) : ℝ) ^ 3 := hr'le.trans (le_self_pow₀ hr1 (by norm_num))
  have h2le1 : (2 : ℝ) ^ (r' - 1) ≤ (2 : ℝ) ^ (2 * r' + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have herr_nn : 0 ≤ err := by dsimp [err]; have := KConst_pos r hσ0 hσ1 hC0; positivity
  let y1 : ℝ := (x / 4) ^ (1 / (r' : ℝ))
  have hx4_pos : 0 < x / 4 := by linarith
  have hlogx4_lo : L / 2 ≤ Real.log (x / 4) := by
    rw [Real.log_div hxpos.ne' (by norm_num)]
    have : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num; linarith [Real.log_two_lt_d9]
    linarith
  have hy1_ge100 : 100 ≤ y1 := by
    have h1 : 100 ≤ Real.log (x / 4) / (r' : ℝ) := by
      have hL_ge2 : 1000 * ((r + 2 : ℕ) : ℝ) / σ0 ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL_ge
      have h3 := (div_le_iff₀ hσ0).mp hL_ge2
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (r' : ℝ))]; nlinarith
    have h2 : (100 : ℝ) ≤ Real.exp 100 := by linarith [exp100_ge_1000]
    have h3 : Real.exp (Real.log (x / 4) / (r' : ℝ)) = y1 := by dsimp [y1]; rw [Real.rpow_def_of_pos hx4_pos]; ring_nf
    exact h2.trans ((Real.exp_le_exp.mpr h1).trans_eq h3)
  have hy1_le_x : y1 ≤ x := by
    have hexp1 : 1 / (r' : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hr'1) (by positivity)
    have h1 := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ x / 4) hexp1
    rw [Real.rpow_one] at h1
    change (x / 4) ^ (1 / (r' : ℝ)) ≤ x; linarith
  have hloglogy1 : |Real.log (Real.log y1) - L2| ≤ Real.log ((r + 2 : ℕ) : ℝ) + 2 := by
    have hly1 : Real.log y1 = Real.log (x / 4) / (r' : ℝ) := by dsimp [y1]; rw [Real.log_rpow hx4_pos]; ring
    have hlogx4_hi : Real.log (x / 4) ≤ L := Real.log_le_log hx4_pos (by linarith)
    have hll_lo : L2 - Real.log 2 - Real.log (r' : ℝ) ≤ Real.log (Real.log y1) := by
      rw [hly1, Real.log_div (by linarith) (by positivity)]
      have h1 := Real.log_le_log (by linarith) hlogx4_lo
      rw [Real.log_div hL_pos.ne' (by norm_num)] at h1; dsimp [L2]; linarith
    have hll_hi : Real.log (Real.log y1) ≤ L2 := by
      rw [hly1, Real.log_div (by linarith) (by positivity)]
      have h1 : Real.log (Real.log (x / 4)) ≤ L2 := Real.log_le_log (by linarith) hlogx4_hi
      have h2 : 0 ≤ Real.log (r' : ℝ) := Real.log_nonneg (by exact_mod_cast hr'1); linarith
    have hlogr : Real.log (r' : ℝ) ≤ Real.log ((r + 2 : ℕ) : ℝ) := Real.log_le_log (by positivity) hr'le
    have hlog2 : Real.log 2 ≤ 2 := by linarith [Real.log_two_lt_d9]
    rw [abs_le]; constructor <;> linarith
  let Py1 := Pall.filter (fun p => p ≤ ⌊y1⌋₊)
  have hPy1_pr : ∀ p ∈ Py1, Nat.Prime p := fun p hp => hPall_pr p (Finset.mem_filter.mp hp).1
  have hPy1_sum : |(∑ p ∈ Py1, (1 : ℝ) / (p : ℝ)) - L2| ≤ AcConst r C0 * Real.log L2 := by
    have h1 := helper_Pall_Py_sum hb0 hx_e100 hbx y1 hy1_ge100 hy1_le_x
    have htri := abs_sub_le (∑ p ∈ Py1, (1 : ℝ) / (p : ℝ)) (Real.log (Real.log y1)) L2
    have h2 : Real.log L2 + 1610 + (Real.log ((r + 2 : ℕ) : ℝ) + 2) ≤ AcConst r C0 * Real.log L2 := by
      have hC0L : 0 ≤ 2 * C0 * Real.log L2 := by positivity
      linarith [helper_AcConst_sum_le (r := r) hC0 hlogL2_10]
    linarith
  have hprod_le : ∀ A ∈ Py1.powersetCard r', 2 ^ varpi * (∏ p ∈ A, p) ≤ N ∧ True := by
    intro A hA; refine ⟨?_, trivial⟩
    obtain ⟨hAS, hAc⟩ := Finset.mem_powersetCard.mp hA
    have h1 : ((∏ p ∈ A, p : ℕ) : ℝ) ≤ y1 ^ r' := by
      rw [Nat.cast_prod]
      calc ∏ p ∈ A, (p : ℝ) ≤ ∏ _p ∈ A, y1 :=
            Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun p hp =>
              (Nat.cast_le.mpr (Finset.mem_filter.mp (hAS hp)).2).trans (Nat.floor_le (by linarith)))
        _ = y1 ^ r' := by rw [Finset.prod_const, hAc]
    have hy1r : y1 ^ r' = x / 4 := by
      dsimp [y1]; rw [← Real.rpow_natCast, ← Real.rpow_mul hx4_pos.le,
        one_div_mul_cancel (by positivity : (r' : ℝ) ≠ 0), Real.rpow_one]
    have h2v_le : ((2 ^ varpi : ℕ) : ℝ) ≤ 2 := by dsimp [varpi, varpiDef]; split_ifs <;> norm_num
    have htot : ((2 ^ varpi * ∏ p ∈ A, p : ℕ) : ℝ) ≤ x := by rw [Nat.cast_mul]; rw [hy1r] at h1; nlinarith
    exact Nat.le_floor htot
  have hlow := helper_Mr_lower_from_sets (N := N) (M := N) hvr (fun _ => True) (Py1.powersetCard r')
    (Finset.powersetCard_mono (Finset.filter_subset _ _)) hprod_le
  simp only [Finset.filter_true] at hlow
  have ha := elemSym_approx_pow r' Py1 hPy1_pr L2 (AcConst r C0 * Real.log L2) (2 * L2)
    hL2_pos.le (mul_nonneg (AcConst_pos r hC0).le hlogL2_pos.le) (by linarith) hPy1_sum (by linarith [hAc_log])
  rw [ite_eq_right hr'0] at ha
  have helem_lo : L2 ^ r' / (r'.factorial : ℝ) - (r' : ℝ) * (2 * L2) ^ (r' - 1) * (AcConst r C0 * Real.log L2 + 2) ≤
      elemSym r' Py1 := by linarith [(abs_le.mp ha).1]
  have herr_bd : (r' : ℝ) * (2 * L2) ^ (r' - 1) * (AcConst r C0 * Real.log L2 + 2) ≤ err / 4 := by
    rw [mul_pow]
    have h1 : AcConst r C0 * Real.log L2 + 2 ≤ (AcConst r C0 + 1) * Real.log L2 := by linarith
    have hm1 := mul_le_mul hrr3 h2le1 (by positivity) (by positivity)
    have hm2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (r' : ℝ) * (2 : ℝ) ^ (r' - 1) * L2 ^ (r' - 1) by positivity)
    have hm3 : (r' : ℝ) * (2 : ℝ) ^ (r' - 1) * L2 ^ (r' - 1) * ((AcConst r C0 + 1) * Real.log L2) ≤
        (10000 : ℝ) * (2 : ℝ) ^ (2 * r' + 2) * ((r + 2 : ℕ) : ℝ) ^ 3 * (AcConst r C0 + 1) * L2 ^ (r' - 1) * Real.log L2 := by
      have hcoef : (r' : ℝ) * (2 : ℝ) ^ (r' - 1) ≤ (10000 : ℝ) * (2 : ℝ) ^ (2 * r' + 2) * ((r + 2 : ℕ) : ℝ) ^ 3 := by
        have hnn : 0 ≤ ((r + 2 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ (2 * r' + 2) := by positivity
        linarith
      have hAc1_nn : 0 ≤ AcConst r C0 + 1 := add_nonneg (AcConst_pos r hC0).le zero_le_one
      have hpos : 0 ≤ (AcConst r C0 + 1) * L2 ^ (r' - 1) * Real.log L2 :=
        mul_nonneg (mul_nonneg hAc1_nn (pow_nonneg hL2_pos.le _)) hlogL2_pos.le
      have hm := mul_le_mul_of_nonneg_right hcoef hpos
      linarith
    dsimp [err] at herr_bud ⊢; linarith
  unfold elemSym at helem_lo
  have hmul := mul_le_mul_of_nonneg_left helem_lo (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ varpi)
  have herr_term_nn : 0 ≤ (r' : ℝ) * (2 * L2) ^ (r' - 1) * (AcConst r C0 * Real.log L2 + 2) :=
    mul_nonneg (by positivity) (add_nonneg (mul_nonneg (AcConst_pos r hC0).le hlogL2_pos.le) (by norm_num))
  have he1 : (1 / (2 : ℝ) ^ varpi) * ((r' : ℝ) * (2 * L2) ^ (r' - 1) * (AcConst r C0 * Real.log L2 + 2)) ≤ err / 4 :=
    (mul_le_of_le_one_left herr_term_nn h1v).trans herr_bd
  dsimp [main]
  linarith [hlow, hmul, he1, show (1 / (2 : ℝ) ^ varpi) * (L2 ^ r' / (r'.factorial : ℝ) -
    (r' : ℝ) * (2 * L2) ^ (r' - 1) * (AcConst r C0 * Real.log L2 + 2)) =
    (1 / (2 : ℝ) ^ varpi) * L2 ^ r' / (r'.factorial : ℝ) -
    (1 / (2 : ℝ) ^ varpi) * ((r' : ℝ) * (2 * L2) ^ (r' - 1) * (AcConst r C0 * Real.log L2 + 2)) by ring]

lemma helper_G_lower_gen {r k M : ℕ} {σ0 C0 x γ y α_out : ℝ} {b : ℤ} {W Wp : Finset ℕ}
    (hk : 1 ≤ k) (hσ0 : 0 < σ0) (hσ1 : σ0 ≤ 1 / 5) (hC0 : 1 ≤ C0)
    (hx : X0Const r σ0 C0 ≤ x) (hb0 : b ≠ 0) (hbx : (b.natAbs : ℝ) ≤ x)
    (hW : ∀ p ∈ W, Nat.Prime p ∧ Odd p ∧ ¬ ((p : ℤ) ∣ b) ∧ (Real.log x) ^ 3 < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp ((Real.log x) ^ (1 / 2 : ℝ)))
    (hWp : ∀ p ∈ Wp, Nat.Prime p ∧ Odd p ∧ ¬ ((p : ℤ) ∣ b) ∧ (Real.log x) ^ 3 < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp ((Real.log x) ^ (1 / 2 : ℝ)))
    (hWWp : W ⊆ Wp) (hvr : varpiDef b ≤ r) (hr'1 : 1 ≤ r - varpiDef b) (hkr' : k ≤ r - varpiDef b)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / 2)
    (hWsum : |(∑ p ∈ W, (1 : ℝ) / (p : ℝ)) - γ * Real.log (Real.log x)| ≤ C0 * Real.log (Real.log (Real.log x)))
    (hy100 : 100 ≤ y) (hWle_y : Real.exp ((Real.log x) ^ (1 / 2 : ℝ)) ≤ y) (hyx : y ≤ x)
    (hMy : 2 * y ^ (r - varpiDef b) ≤ (M : ℝ))
    (hα0 : 0 ≤ α_out) (hα1 : α_out ≤ 1 - γ)
    (hS2_sum : |(∑ p ∈ ((Finset.Icc 1 ⌊x⌋₊).filter (fun p => Nat.Prime p ∧ Odd p ∧ ¬ ((p : ℤ) ∣ b))).filter
        (fun p => p ≤ ⌊y⌋₊) \ Wp, (1 : ℝ) / (p : ℝ)) - α_out * Real.log (Real.log x)| ≤
      AcConst r C0 * Real.log (Real.log (Real.log x))) :
    let L2 := Real.log (Real.log x)
    let varpi := varpiDef b
    let r' := r - varpi
    let main := (1 / (2 : ℝ) ^ varpi) * L2 ^ r' / (r'.factorial : ℝ)
    let err := KConst r σ0 C0 * L2 ^ (r' - 1) * Real.log L2
    (∑ i ∈ Finset.Icc k r', (Nat.choose r' i : ℝ) * γ ^ i * α_out ^ (r' - i)) * main - err / 2 ≤
      MrDef r b ((Finset.range (M + 1)).filter (fun d => inGDef k W Wp d)) := by
  intro L2 varpi r' main err
  let L := Real.log x
  let N := ⌊x⌋₊
  let Pall := (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ Odd p ∧ ¬ ((p : ℤ) ∣ b))
  let S2 := Pall.filter (fun p => p ≤ ⌊y⌋₊) \ Wp
  obtain ⟨hxpos, hx_e100, _, _, _, hL_1000, hL_pos,
    _, _, hL2_100, hL2_pos, hlogL2_10, hlogL2_pos, _, hAc_log, hAc_100, hlogL2_2000⟩ :=
    scale_facts (r := r) hσ0 hσ1 hC0 hx
  have hPall_pr : ∀ p ∈ Pall, Nat.Prime p := fun p hp => (Finset.mem_filter.mp hp).2.1
  have hPall_odd : ∀ p ∈ Pall, Odd p := fun p hp => (Finset.mem_filter.mp hp).2.2.1
  have hW_pr : ∀ p ∈ W, Nat.Prime p := fun p hp => (hW p hp).1
  have hS2_pr : ∀ p ∈ S2, Nat.Prime p := fun p hp => hPall_pr p (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1
  have hWp_sub_Pall : Wp ⊆ Pall := fun p hp => by
    obtain ⟨hpr, hodd, hndvd, _, hle⟩ := hWp p hp
    have hsqrtL : L ^ (1 / 2 : ℝ) ≤ L := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ L) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, Nat.le_floor (hle.trans ((Real.exp_le_exp.mpr hsqrtL).trans_eq (Real.exp_log hxpos)))⟩, hpr, hodd, hndvd⟩
  have hW_ge100 : ∀ p ∈ W, Nat.Prime p ∧ 100 ≤ (p : ℝ) := fun p hp => by
    obtain ⟨hpr, _, _, hgt, _⟩ := hW p hp
    have hL3 : (100 : ℝ) ≤ L ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1000) hL_1000 3]
    exact ⟨hpr, by linarith⟩
  have hPall_sum_le : ∑ p ∈ Pall, (1 : ℝ) / (p : ℝ) ≤ 2 * L2 := by
    have h1 := helper_Pall_Py_sum hb0 hx_e100 hbx x (by linarith) le_rfl
    have hPall_eq : Pall.filter (fun p => p ≤ ⌊x⌋₊) = Pall := by ext p; simp only [Finset.mem_filter, Pall, Finset.mem_Icc, N]; tauto
    rw [hPall_eq] at h1
    have h2 := (abs_le.mp h1).2
    have h3 : Real.log L2 + 1610 ≤ L2 := by linarith
    linarith
  have hdisj : Disjoint W S2 := Finset.disjoint_left.mpr fun p hpW hpS2 => (Finset.mem_sdiff.mp hpS2).2 (hWWp hpW)
  let GoodA : Finset (Finset ℕ) :=
    ((W ∪ S2).powersetCard r').filter (fun A =>
      (A.filter (fun p => p ∈ W)).card ≥ k ∧
      (∀ p ∈ A, ∀ p' ∈ A, p ∈ W → p' ∈ W → p < p' → 8 * Real.log (p : ℝ) ≤ Real.log (p' : ℝ)))
  have hGood_sub : GoodA ⊆ Pall.powersetCard r' :=
    (Finset.filter_subset _ _).trans (Finset.powersetCard_mono
      (Finset.union_subset (hWWp.trans hWp_sub_Pall) ((Finset.sdiff_subset).trans (Finset.filter_subset _ _))))
  have hGood_prop : ∀ A ∈ GoodA, 2 ^ varpi * (∏ p ∈ A, p) ≤ M ∧ inGDef k W Wp (2 ^ varpi * (∏ p ∈ A, p)) := by
    intro A hA
    obtain ⟨hAp, hcardW, hspace⟩ := Finset.mem_filter.mp hA
    obtain ⟨hA_u, hAc⟩ := Finset.mem_powersetCard.mp hAp
    have hApr : ∀ p ∈ A, Nat.Prime p := fun p hp => hPall_pr p ((Finset.mem_powersetCard.mp (hGood_sub hA)).1 hp)
    have hAodd : ∀ p ∈ A, Odd p := fun p hp => hPall_odd p ((Finset.mem_powersetCard.mp (hGood_sub hA)).1 hp)
    obtain ⟨hd'_pos, hsq', hpf', _, _⟩ := prod_primes_facts hApr
    have hle_y : ∀ p ∈ A, (p : ℝ) ≤ y := fun p hp =>
      (Finset.mem_union.mp (hA_u hp)).elim
        (fun hpW => (hW p hpW).2.2.2.2.trans hWle_y)
        (fun hpS2 => (Nat.cast_le.mpr (Finset.mem_filter.mp (Finset.mem_sdiff.mp hpS2).1).2).trans (Nat.floor_le (by linarith)))
    have hprod_le : ((∏ p ∈ A, p : ℕ) : ℝ) ≤ y ^ r' := by
      rw [Nat.cast_prod]
      calc ∏ p ∈ A, (p : ℝ) ≤ ∏ _p ∈ A, y := Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) hle_y
        _ = y ^ r' := by rw [Finset.prod_const, hAc]
    have h2v_le : ((2 ^ varpi : ℕ) : ℝ) ≤ 2 := by dsimp [varpi, varpiDef]; split_ifs <;> norm_num
    have hleM : 2 ^ varpi * (∏ p ∈ A, p) ≤ M := by
      have hR : ((2 ^ varpi * ∏ p ∈ A, p : ℕ) : ℝ) ≤ (M : ℝ) := by
        rw [Nat.cast_mul]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ y) r']
      exact_mod_cast hR
    refine ⟨hleM, ?_, ?_, ?_⟩
    · by_cases hbe : Even b
      · have hv0 : varpi = 0 := by dsimp [varpi, varpiDef]; rw [ite_eq_left hbe]
        rw [hv0, pow_zero, one_mul]; exact hsq'
      · have hv1 : varpi = 1 := by dsimp [varpi, varpiDef]; rw [ite_eq_right hbe]
        rw [hv1, pow_one]
        have hcop2 : Nat.Coprime 2 (∏ p ∈ A, p) := Nat.Coprime.prod_right fun p hp =>
          Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 => Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr h2) (hAodd p hp)
        exact (Nat.squarefree_mul hcop2).mpr ⟨Nat.prime_two.squarefree, hsq'⟩
    · have hsub_pf : A.filter (fun p => p ∈ W) ⊆ (2 ^ varpi * ∏ p ∈ A, p).primeFactors.filter (fun p => p ∈ W) :=
        fun p hp => by
          obtain ⟨hpA, hpW⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hApr p hpA,
            dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hpA) _,
            mul_ne_zero (pow_ne_zero _ (by norm_num)) hd'_pos.ne'⟩, hpW⟩
      exact le_trans hcardW (Finset.card_le_card hsub_pf)
    · intro p hp p' hp' hpWp hp'Wp hlt
      have mem_of_pf : ∀ q, q ∈ (2 ^ varpi * ∏ u ∈ A, u).primeFactors → q ∈ Wp → q ∈ W ∧ q ∈ A := by
        intro q hq hqWp
        obtain ⟨hpr, hqd, _⟩ := Nat.mem_primeFactors.mp hq
        have hcop2 : Nat.Coprime q (2 ^ varpi) := Nat.Coprime.pow_right _
          ((Nat.coprime_primes hpr Nat.prime_two).mpr (fun h => Nat.not_odd_iff_even.mpr even_two (h ▸ (hWp q hqWp).2.1)))
        have hqA : q ∈ A := by rw [← hpf']; exact Nat.mem_primeFactors.mpr ⟨hpr, hcop2.dvd_of_dvd_mul_left hqd, hd'_pos.ne'⟩
        exact ⟨(Finset.mem_union.mp (hA_u hqA)).resolve_right (fun h => (Finset.mem_sdiff.mp h).2 hqWp), hqA⟩
      obtain ⟨hpW, hpA⟩ := mem_of_pf p hp hpWp
      obtain ⟨hp'W, hp'A⟩ := mem_of_pf p' hp' hp'Wp
      exact hspace p hpA p' hp'A hpW hp'W hlt
  have hlow := helper_Mr_lower_from_sets (N := N) (M := M) hvr (fun d => inGDef k W Wp d) GoodA hGood_sub hGood_prop
  let AllG := ((W ∪ S2).powersetCard r').filter (fun A => (A.filter (fun p => p ∈ W)).card ≥ k)
  let BadClose := AllG.filter (fun A : Finset ℕ =>
    ∃ p : ℕ, p ∈ A ∧ ∃ p' : ℕ, p' ∈ A ∧ p ∈ W ∧ p' ∈ W ∧ p < p' ∧ Real.log (p' : ℝ) < 8 * Real.log (p : ℝ))
  have hGood_diff : ∑ A ∈ GoodA, ∏ p ∈ A, (1 : ℝ) / (p : ℝ) =
      (∑ A ∈ AllG, ∏ p ∈ A, (1 : ℝ) / (p : ℝ)) - (∑ A ∈ BadClose, ∏ p ∈ A, (1 : ℝ) / (p : ℝ)) := by
    have hdisjG : Disjoint GoodA BadClose := by
      rw [Finset.disjoint_left]; intro A h1 h2
      obtain ⟨_, _, hsp⟩ := Finset.mem_filter.mp h1
      obtain ⟨_, p, hpA, p', hp'A, hpW, hp'W, hlt, hlog⟩ := Finset.mem_filter.mp h2
      linarith [hsp p hpA p' hp'A hpW hp'W hlt]
    have huG : GoodA ∪ BadClose = AllG := by
      ext A; simp only [Finset.mem_union, Finset.mem_filter, GoodA, BadClose, AllG]
      constructor
      · rintro (⟨h1, h2, _⟩ | ⟨⟨h1, h2⟩, _⟩) <;> exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        by_cases h : ∀ p ∈ A, ∀ p' ∈ A, p ∈ W → p' ∈ W → p < p' → 8 * Real.log (p : ℝ) ≤ Real.log (p' : ℝ)
        · exact Or.inl ⟨h1, h2, h⟩
        · push Not at h; exact Or.inr ⟨⟨h1, h2⟩, h⟩
    have := Finset.sum_union hdisjG (f := fun A : Finset ℕ => ∏ p ∈ A, (1 : ℝ) / (p : ℝ))
    rw [huG] at this; linarith
  have hAllG_eq : ∑ A ∈ AllG, ∏ p ∈ A, (1 : ℝ) / (p : ℝ) =
      ∑ i ∈ Finset.Icc k r', elemSym i W * elemSym (r' - i) S2 := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := AllG) (t := Finset.Icc k r')
      (g := fun A => (A.filter (fun p => p ∈ W)).card)
      (fun A hA => by
        obtain ⟨hAp, hge⟩ := Finset.mem_filter.mp hA
        exact Finset.mem_Icc.mpr ⟨hge, (Finset.card_filter_le A _).trans_eq (Finset.mem_powersetCard.mp hAp).2⟩)
      (fun A => ∏ p ∈ A, (1 : ℝ) / (p : ℝ))
    rw [← hfib]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hik, hir'⟩ := Finset.mem_Icc.mp hi
    rw [← elemSym_union_split hdisj r' i hir']
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext A; simp only [Finset.mem_filter, AllG]
    exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, by omega⟩, h3⟩⟩
  have hW_sum_le : ∑ p ∈ W, (1 : ℝ) / (p : ℝ) ≤ 2 * L2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (hWWp.trans hWp_sub_Pall) (fun _ _ _ => by positivity)).trans hPall_sum_le
  have hS2_sum_le : ∑ p ∈ S2, (1 : ℝ) / (p : ℝ) ≤ 2 * L2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset.trans (Finset.filter_subset _ _)) (fun _ _ _ => by positivity)).trans hPall_sum_le
  have hBadClose_le : ∑ A ∈ BadClose, ∏ p ∈ A, (1 : ℝ) / (p : ℝ) ≤
      1303 * ((r' + 1 : ℕ) : ℝ) * (2 * L2) ^ (r' - 1) := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := BadClose) (t := Finset.Icc k r')
      (g := fun A => (A.filter (fun p => p ∈ W)).card)
      (fun A hA => by
        obtain ⟨hAll, _⟩ := Finset.mem_filter.mp hA
        obtain ⟨hAp, hge⟩ := Finset.mem_filter.mp hAll
        exact Finset.mem_Icc.mpr ⟨hge, (Finset.card_filter_le A _).trans_eq (Finset.mem_powersetCard.mp hAp).2⟩)
      (fun A => ∏ p ∈ A, (1 : ℝ) / (p : ℝ))
    rw [← hfib]
    have hterm_i : ∀ i ∈ Finset.Icc k r',
        ∑ A ∈ BadClose.filter (fun A => (A.filter (fun p => p ∈ W)).card = i), ∏ p ∈ A, (1 : ℝ) / (p : ℝ) ≤
          1303 * (2 * L2) ^ (r' - 1) := by
      intro i hi
      obtain ⟨_, hir'⟩ := Finset.mem_Icc.mp hi
      by_cases hi2 : 2 ≤ i
      · let B1 := (W.powersetCard i).filter (fun A1 : Finset ℕ =>
          ∃ p : ℕ, p ∈ A1 ∧ ∃ p' : ℕ, p' ∈ A1 ∧ p < p' ∧ Real.log (p' : ℝ) < 8 * Real.log (p : ℝ))
        have hsub_im : BadClose.filter (fun A => (A.filter (fun p => p ∈ W)).card = i) ⊆
            (B1 ×ˢ S2.powersetCard (r' - i)).image (fun p => p.1 ∪ p.2) := by
          intro A hA
          obtain ⟨hBC, hci⟩ := Finset.mem_filter.mp hA
          obtain ⟨hAll, p, hpA, p', hp'A, hpW, hp'W, hlt, hlog⟩ := Finset.mem_filter.mp hBC
          obtain ⟨hAp, _⟩ := Finset.mem_filter.mp hAll
          obtain ⟨hAu, hAc⟩ := Finset.mem_powersetCard.mp hAp
          let A1 := A.filter (fun q => q ∈ W)
          let A2 := A.filter (fun q => q ∉ W)
          have hA12_u : A1 ∪ A2 = A := Finset.filter_union_filter_not_eq _ A
          have hA12_d : Disjoint A1 A2 := Finset.disjoint_filter_filter_not A A _
          have hc2 : A2.card = r' - i := by have := Finset.card_union_of_disjoint hA12_d; rw [hA12_u, hAc, hci] at this; omega
          have hA2S2 : A2 ⊆ S2 := fun q hq => (Finset.mem_union.mp (hAu (Finset.mem_filter.mp hq).1)).resolve_left (Finset.mem_filter.mp hq).2
          exact Finset.mem_image.mpr ⟨(A1, A2), Finset.mem_product.mpr ⟨
            Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun q hq => (Finset.mem_filter.mp hq).2, hci⟩,
              p, Finset.mem_filter.mpr ⟨hpA, hpW⟩, p', Finset.mem_filter.mpr ⟨hp'A, hp'W⟩, hlt, hlog⟩,
            Finset.mem_powersetCard.mpr ⟨hA2S2, hc2⟩⟩, hA12_u⟩
        have h1 := (Finset.sum_le_sum_of_subset_of_nonneg (f := fun A : Finset ℕ => ∏ q ∈ A, (1 : ℝ) / (q : ℝ)) hsub_im
          (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)).trans
          (Finset.sum_image_le_of_nonneg (f := fun A : Finset ℕ => ∏ q ∈ A, (1 : ℝ) / (q : ℝ)) (fun _ _ => Finset.prod_nonneg fun _ _ => by positivity))
        have h2 : ∑ p ∈ B1 ×ˢ S2.powersetCard (r' - i), ∏ q ∈ p.1 ∪ p.2, (1 : ℝ) / (q : ℝ) =
            (∑ A1 ∈ B1, ∏ q ∈ A1, (1 : ℝ) / (q : ℝ)) * elemSym (r' - i) S2 := by
          unfold elemSym; rw [Finset.sum_mul_sum, ← Finset.sum_product']
          refine Finset.sum_congr rfl fun p hp => ?_
          obtain ⟨h1', h2'⟩ := Finset.mem_product.mp hp
          exact Finset.prod_union (hdisj.mono (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h1').1).1
            (Finset.mem_powersetCard.mp h2').1)
        rw [h2] at h1
        have hB1_le : ∑ A1 ∈ B1, ∏ q ∈ A1, (1 : ℝ) / (q : ℝ) ≤ 1303 * (2 * L2) ^ (i - 1) :=
          (sum_close_pairs_W_le i W hW_ge100 hi2).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hW_sum_le _) (by norm_num))
        have hS2_le : elemSym (r' - i) S2 ≤ (2 * L2) ^ (r' - i) :=
          (elemSym_le_pow (r' - i) S2).trans ((div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos _)).trans
            (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hS2_sum_le _))
        calc
          ∑ A ∈ BadClose.filter (fun A => (A.filter (fun p => p ∈ W)).card = i), ∏ p ∈ A, (1 : ℝ) / (p : ℝ)
            ≤ (1303 * (2 * L2) ^ (i - 1)) * (2 * L2) ^ (r' - i) :=
              h1.trans (mul_le_mul hB1_le hS2_le (elemSym_nonneg _ _) (by positivity))
          _ = 1303 * (2 * L2) ^ (r' - 1) := by rw [mul_assoc, ← pow_add, show i - 1 + (r' - i) = r' - 1 by omega]
      · have hemp : BadClose.filter (fun A => (A.filter (fun p => p ∈ W)).card = i) = ∅ := by
          ext A; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨hBC, hci⟩
          obtain ⟨_, p, hpA, p', hp'A, hpW, hp'W, hlt, _⟩ := Finset.mem_filter.mp hBC
          have hsub : ({p, p'} : Finset ℕ) ⊆ A.filter (fun q => q ∈ W) := by
            intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨hpA, hpW⟩
            · exact Finset.mem_filter.mpr ⟨hp'A, hp'W⟩
          have := Finset.card_le_card hsub; rw [Finset.card_pair (by omega : p ≠ p')] at this; omega
        rw [hemp, Finset.sum_empty]; positivity
    have hs := Finset.sum_le_sum hterm_i
    rw [Finset.sum_const, nsmul_eq_mul] at hs
    have hc : ((Finset.Icc k r').card : ℝ) ≤ ((r' + 1 : ℕ) : ℝ) := by
      rw [Nat.card_Icc]; exact_mod_cast (show r' + 1 - k ≤ r' + 1 by omega)
    exact hs.trans (by have := mul_le_mul_of_nonneg_right hc (show 0 ≤ 1303 * (2 * L2) ^ (r' - 1) by positivity); linarith)
  have hAllG_lo : (∑ i ∈ Finset.Icc k r', (Nat.choose r' i : ℝ) * γ ^ i * α_out ^ (r' - i)) *
      (L2 ^ r' / (r'.factorial : ℝ)) -
      ((r' + 1 : ℕ) : ℝ) * (10 * ((r + 2 : ℕ) : ℝ) * (2 : ℝ) ^ r' * (AcConst r C0 + 1) * L2 ^ (r' - 1) * Real.log L2) ≤
      ∑ i ∈ Finset.Icc k r', elemSym i W * elemSym (r' - i) S2 := by
    have hpt : ∀ i ∈ Finset.Icc k r',
        (Nat.choose r' i : ℝ) * γ ^ i * α_out ^ (r' - i) * (L2 ^ r' / (r'.factorial : ℝ)) -
        10 * ((r + 2 : ℕ) : ℝ) * (2 : ℝ) ^ r' * (AcConst r C0 + 1) * L2 ^ (r' - 1) * Real.log L2 ≤
        elemSym i W * elemSym (r' - i) S2 := by
      intro i hi
      have hW_Ac : |(∑ p ∈ W, (1 : ℝ) / (p : ℝ)) - γ * L2| ≤ AcConst r C0 * Real.log L2 :=
        hWsum.trans (mul_le_mul_of_nonneg_right (by
          have : 0 ≤ Real.log ((r + 2 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ r + 2 by omega))
          unfold AcConst; linarith) hlogL2_pos.le)
      have ha := helper_prod_elem_approx hr'1 (by omega) hC0 hL2_pos hlogL2_10 hAc_log W S2 γ α_out i
        hW_pr hS2_pr hγ0 (by linarith) hα0 (by linarith) (Finset.mem_Icc.mp hi).2 hW_Ac hS2_sum
      linarith [(abs_le.mp ha).1]
    have hs := Finset.sum_le_sum hpt
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul] at hs
    have hc : ((Finset.Icc k r').card : ℝ) ≤ ((r' + 1 : ℕ) : ℝ) := by
      rw [Nat.card_Icc]; exact_mod_cast (show r' + 1 - k ≤ r' + 1 by omega)
    have hAc0 : 0 ≤ AcConst r C0 + 1 := by linarith [AcConst_pos r hC0]
    have h2 := mul_le_mul_of_nonneg_right hc
      (show 0 ≤ 10 * ((r + 2 : ℕ) : ℝ) * (2 : ℝ) ^ r' * (AcConst r C0 + 1) * L2 ^ (r' - 1) * Real.log L2 by positivity)
    linarith
  have herr_bud := helper_err_budget (r := r) (r' := r') (by omega) hσ0 hσ1 hC0 hL2_pos hlogL2_pos
  have herr_G : ((r' + 1 : ℕ) : ℝ) * (10 * ((r + 2 : ℕ) : ℝ) * (2 : ℝ) ^ r' * (AcConst r C0 + 1) * L2 ^ (r' - 1) * Real.log L2) +
      1303 * ((r' + 1 : ℕ) : ℝ) * (2 * L2) ^ (r' - 1) ≤ err / 2 := by
    have hr1 : (1 : ℝ) ≤ ((r + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ r + 2 by omega)
    have hr1_le : ((r' + 1 : ℕ) : ℝ) ≤ ((r + 2 : ℕ) : ℝ) := by exact_mod_cast (show r' + 1 ≤ r + 2 by omega)
    have hr3 : ((r + 2 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ) ≤ ((r + 2 : ℕ) : ℝ) ^ 3 := by
      have hsq_nn : 0 ≤ ((r + 2 : ℕ) : ℝ) ^ 2 := sq_nonneg _
      have hm := mul_le_mul_of_nonneg_left hr1 hsq_nn
      calc ((r + 2 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ) = ((r + 2 : ℕ) : ℝ) ^ 2 * 1 := by ring
        _ ≤ ((r + 2 : ℕ) : ℝ) ^ 2 * ((r + 2 : ℕ) : ℝ) := hm
        _ = ((r + 2 : ℕ) : ℝ) ^ 3 := by ring
    have hAc0 : 0 ≤ AcConst r C0 + 1 := add_nonneg (AcConst_pos r hC0).le zero_le_one
    have hL2p_nn : 0 ≤ L2 ^ (r' - 1) := pow_nonneg hL2_pos.le _
    have h2le1 : (2 : ℝ) ^ r' ≤ (2 : ℝ) ^ (2 * r' + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2le2 : (2 : ℝ) ^ (r' - 1) ≤ (2 : ℝ) ^ (2 * r' + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hB1 : ((r' + 1 : ℕ) : ℝ) * (10 * ((r + 2 : ℕ) : ℝ) * (2 : ℝ) ^ r' * (AcConst r C0 + 1) * L2 ^ (r' - 1) * Real.log L2) ≤
        10 * (2 : ℝ) ^ (2 * r' + 2) * ((r + 2 : ℕ) : ℝ) ^ 3 * (AcConst r C0 + 1) * L2 ^ (r' - 1) * Real.log L2 := by
      have h1' := mul_le_mul ((mul_le_mul_of_nonneg_right hr1_le (by positivity)).trans hr3) h2le1 (by positivity) (by positivity)
      have hposB : 0 ≤ 10 * (AcConst r C0 + 1) * L2 ^ (r' - 1) * Real.log L2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hAc0) hL2p_nn) hlogL2_pos.le
      have h2' := mul_le_mul_of_nonneg_right h1' hposB
      linarith
    have hB2 : 1303 * ((r' + 1 : ℕ) : ℝ) * (2 * L2) ^ (r' - 1) ≤
        1303 * (2 : ℝ) ^ (2 * r' + 2) * ((r + 2 : ℕ) : ℝ) ^ 3 * (AcConst r C0 + 1) * L2 ^ (r' - 1) * Real.log L2 := by
      rw [mul_pow]
      have hrr3 : ((r' + 1 : ℕ) : ℝ) ≤ ((r + 2 : ℕ) : ℝ) ^ 3 := hr1_le.trans (le_self_pow₀ hr1 (by norm_num))
      have h1' := mul_le_mul hrr3 h2le2 (by positivity) (by positivity)
      have h2' : (1 : ℝ) ≤ (AcConst r C0 + 1) * Real.log L2 :=
        one_le_mul_of_one_le_of_one_le (by linarith only [AcConst_pos r hC0]) (by linarith only [hlogL2_10])
      have h3' := mul_le_mul h1' h2' (by norm_num) (by positivity)
      have h4' := mul_le_mul_of_nonneg_right h3' (pow_nonneg hL2_pos.le (r' - 1))
      linarith
    have herr_nn : 0 ≤ err := by dsimp [err]; have := KConst_pos r hσ0 hσ1 hC0; positivity
    dsimp [err] at herr_bud ⊢; linarith
  have h1v : (1 / (2 : ℝ) ^ varpi) ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  have herr_nn : 0 ≤ err := by dsimp [err]; have := KConst_pos r hσ0 hσ1 hC0; positivity
  have hGood_lo : (∑ i ∈ Finset.Icc k r', (Nat.choose r' i : ℝ) * γ ^ i * α_out ^ (r' - i)) *
      (L2 ^ r' / (r'.factorial : ℝ)) - err / 2 ≤ ∑ A ∈ GoodA, ∏ p ∈ A, (1 : ℝ) / (p : ℝ) := by
    linarith [hGood_diff, hAllG_eq, hBadClose_le, hAllG_lo, herr_G]
  have hmul := mul_le_mul_of_nonneg_left hGood_lo (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ varpi)
  have he1 : (1 / (2 : ℝ) ^ varpi) * (err / 2) ≤ err / 2 := mul_le_of_le_one_left (by positivity) h1v
  dsimp [main]
  linarith [hlow, hmul, he1, show (1 / (2 : ℝ) ^ varpi) *
    ((∑ i ∈ Finset.Icc k r', (Nat.choose r' i : ℝ) * γ ^ i * α_out ^ (r' - i)) * (L2 ^ r' / (r'.factorial : ℝ)) - err / 2) =
    (∑ i ∈ Finset.Icc k r', (Nat.choose r' i : ℝ) * γ ^ i * α_out ^ (r' - i)) * ((1 / (2 : ℝ) ^ varpi) * L2 ^ r' / (r'.factorial : ℝ)) -
    (1 / (2 : ℝ) ^ varpi) * (err / 2) by ring]

lemma helper_ineq3 {r k : ℕ} {σ0 C0 x γ : ℝ} {b : ℤ} {W Wp : Finset ℕ}
    (hk : 1 ≤ k) (hσ0 : 0 < σ0) (hσ1 : σ0 ≤ 1 / 5) (hC0 : 1 ≤ C0)
    (hx : X0Const r σ0 C0 ≤ x) (hb0 : b ≠ 0) (hbx : (b.natAbs : ℝ) ≤ x)
    (hWp : ∀ p ∈ Wp, Nat.Prime p ∧ Odd p ∧ ¬ ((p : ℤ) ∣ b) ∧ (Real.log x) ^ 3 < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp ((Real.log x) ^ (1 / 2 : ℝ)))
    (hWWp : W ⊆ Wp)
    (hWpDiff : (∑ p ∈ Wp.filter (fun p => p ∉ W), (1 : ℝ) / (p : ℝ)) ≤ C0 * Real.log (Real.log (Real.log x)))
    (hvr : varpiDef b ≤ r) (hr'1 : 1 ≤ r - varpiDef b) (hkr' : k ≤ r - varpiDef b)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / 2)
    (hWsum : |(∑ p ∈ W, (1 : ℝ) / (p : ℝ)) - γ * Real.log (Real.log x)| ≤ C0 * Real.log (Real.log (Real.log x))) :
    let L2 := Real.log (Real.log x)
    let varpi := varpiDef b
    let r' := r - varpi
    let main := (1 / (2 : ℝ) ^ varpi) * L2 ^ r' / (r'.factorial : ℝ)
    let err := KConst r σ0 C0 * L2 ^ (r' - 1) * Real.log L2
    let beta := ∑ i ∈ Finset.Icc k r', (Nat.choose r' i : ℝ) * γ ^ i * (1 - γ) ^ (r' - i)
    MrDef r b ((Finset.range (⌊x⌋₊ + 1)).filter (fun d => inUDef k Wp d)) ≤ beta * main + err := by
  intro L2 varpi r' main err beta
  let L := Real.log x
  let N := ⌊x⌋₊
  let Pall := (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ Odd p ∧ ¬ ((p : ℤ) ∣ b))
  let P2 := insert 2 Pall
  let Sout := Pall \ Wp
  let validD' : ℕ → Prop := fun d' => ArithmeticFunction.cardFactors d' = r' ∧ ∀ p ∈ d'.primeFactors, p ∈ P2
  obtain ⟨hxpos, hx_e100, hx_1000, _, _, hL_1000, _, _, _, hL2_100, hL2_pos, hlogL2_10, hlogL2_pos, _, hAc_log, hAc_100, hlogL2_2000⟩ :=
    scale_facts (r := r) hσ0 hσ1 hC0 hx
  have hPall_pr : ∀ p ∈ Pall, Nat.Prime p := fun p hp => (Finset.mem_filter.mp hp).2.1
  have hP2_pr : ∀ p ∈ P2, Nat.Prime p := fun p hp => (Finset.mem_insert.mp hp).elim (fun h => h ▸ Nat.prime_two) (fun h => hPall_pr p h)
  have hWp_pr : ∀ p ∈ Wp, Nat.Prime p := fun p hp => (hWp p hp).1
  have hSout_pr : ∀ p ∈ Sout, Nat.Prime p := fun p hp => hPall_pr p (Finset.mem_sdiff.mp hp).1
  have hWp_sub_Pall : Wp ⊆ Pall := fun p hp => by
    obtain ⟨hpr, hodd, hndvd, _, hle⟩ := hWp p hp
    have hsqrtL : L ^ (1 / 2 : ℝ) ≤ L := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ L) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, Nat.le_floor (hle.trans ((Real.exp_le_exp.mpr hsqrtL).trans_eq (Real.exp_log hxpos)))⟩, hpr, hodd, hndvd⟩
  have hPall_sum : |(∑ p ∈ Pall, (1 : ℝ) / (p : ℝ)) - L2| ≤ Real.log L2 + 1610 := by
    have h1 := helper_Pall_Py_sum hb0 hx_e100 hbx x (by linarith) le_rfl
    have hPall_eq : Pall.filter (fun p => p ≤ ⌊x⌋₊) = Pall := by ext p; simp only [Finset.mem_filter, Pall, Finset.mem_Icc, N]; tauto
    rwa [hPall_eq] at h1
  have hP2_sum : ∑ p ∈ P2, (1 : ℝ) / (p : ℝ) ≤ 2 * L2 := by
    have h2 : ∑ p ∈ P2, (1 : ℝ) / (p : ℝ) ≤ (1 / 2 : ℝ) + ∑ p ∈ Pall, (1 : ℝ) / (p : ℝ) := by
      dsimp only [P2]; by_cases h2m : 2 ∈ Pall
      · rw [Finset.insert_eq_of_mem h2m]; linarith
      · rw [Finset.sum_insert h2m]; norm_num
    have h3 := (abs_le.mp hPall_sum).2
    have h4 : Real.log L2 + 1611 ≤ L2 := by linarith
    linarith
  have hWp_sum : |(∑ p ∈ Wp, (1 : ℝ) / (p : ℝ)) - γ * L2| ≤ 2 * C0 * Real.log L2 := by
    have hsd : ∑ p ∈ Wp, (1 : ℝ) / (p : ℝ) - ∑ p ∈ W, (1 : ℝ) / (p : ℝ) = ∑ p ∈ Wp.filter (fun p => p ∉ W), (1 : ℝ) / (p : ℝ) := by
      have h1 := Finset.sum_sdiff hWWp (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
      have h2 : Wp \ W = Wp.filter (fun p => p ∉ W) := by ext p; simp [Finset.mem_sdiff, Finset.mem_filter]
      rw [h2] at h1; linarith
    have hnn : 0 ≤ ∑ p ∈ Wp.filter (fun p => p ∉ W), (1 : ℝ) / (p : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
    rw [abs_le] at hWsum ⊢; constructor <;> linarith
  have hSout_sum : |(∑ p ∈ Sout, (1 : ℝ) / (p : ℝ)) - (1 - γ) * L2| ≤ AcConst r C0 * Real.log L2 := by
    have hsd : ∑ p ∈ Sout, (1 : ℝ) / (p : ℝ) = (∑ p ∈ Pall, (1 : ℝ) / (p : ℝ)) - (∑ p ∈ Wp, (1 : ℝ) / (p : ℝ)) := by
      have := Finset.sum_sdiff hWp_sub_Pall (f := fun p : ℕ => (1 : ℝ) / (p : ℝ)); linarith
    rw [hsd]; rw [abs_le] at hPall_sum hWp_sum ⊢
    have h1 : Real.log L2 + 1610 + 2 * C0 * Real.log L2 ≤ AcConst r C0 * Real.log L2 := by
      have : 0 ≤ Real.log ((r + 2 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ r + 2 by omega))
      unfold AcConst; nlinarith
    constructor <;> linarith
  have hred := helper_Mr_reduce_le hvr hr'1 ((Finset.range (N + 1)).filter (fun d => inUDef k Wp d)) (Finset.filter_subset _ _)
  obtain ⟨hbad_err, hrho_err⟩ := helper_bad_and_rho_err (N := N) hr'1 hP2_pr (Finset.mem_insert_self 2 Pall) (by linarith) hP2_sum
  have hsplit_U : ∑ d' ∈ (Finset.range (N + 1)).filter
      (fun d' : ℕ => 2 ^ varpi * d' ∈ (Finset.range (N + 1)).filter (fun d => inUDef k Wp d) ∧ validD' d'),
      rhoFn d' / (d' : ℝ) ≤
      (∑ d' ∈ (Finset.range (N + 1)).filter (fun d' => validD' d' ∧ (¬ Squarefree d' ∨ 2 ∣ d')), rhoFn d' / (d' : ℝ)) +
      (∑ d' ∈ (Finset.range (N + 1)).filter validD', (rhoFn d' - 1) / (d' : ℝ)) +
      (∑ d' ∈ (Finset.range (N + 1)).filter
        (fun d' => validD' d' ∧ Squarefree d' ∧ ¬ 2 ∣ d' ∧ (d'.primeFactors.filter (fun p => p ∈ Wp)).card ≥ k),
        (1 : ℝ) / (d' : ℝ)) := by
    let SU := (Finset.range (N + 1)).filter
      (fun d' : ℕ => 2 ^ varpi * d' ∈ (Finset.range (N + 1)).filter (fun d => inUDef k Wp d) ∧ validD' d')
    rw [← Finset.sum_filter_add_sum_filter_not SU (fun d' => ¬ Squarefree d' ∨ 2 ∣ d')]
    have hsub1 : SU.filter (fun d' => ¬ Squarefree d' ∨ 2 ∣ d') ⊆
        (Finset.range (N + 1)).filter (fun d' => validD' d' ∧ (¬ Squarefree d' ∨ 2 ∣ d')) := fun d' hd' => by
      obtain ⟨hSU, hbad⟩ := Finset.mem_filter.mp hd'
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hSU).1, (Finset.mem_filter.mp hSU).2.2, hbad⟩
    have hsub2 : SU.filter (fun d' => ¬ (¬ Squarefree d' ∨ 2 ∣ d')) ⊆
        (Finset.range (N + 1)).filter
          (fun d' => validD' d' ∧ Squarefree d' ∧ ¬ 2 ∣ d' ∧ (d'.primeFactors.filter (fun p => p ∈ Wp)).card ≥ k) := by
      intro d' hd'
      obtain ⟨hSU, hgood⟩ := Finset.mem_filter.mp hd'
      obtain ⟨hd'R, hmem, hv⟩ := Finset.mem_filter.mp hSU
      rw [not_or, not_not] at hgood
      have hinU : ((2 ^ varpi * d').primeFactors.filter (fun p => p ∈ Wp)).card ≥ k := (Finset.mem_filter.mp hmem).2
      have hpf_eq : (2 ^ varpi * d').primeFactors.filter (fun p => p ∈ Wp) = d'.primeFactors.filter (fun p => p ∈ Wp) := by
        ext p; simp only [Finset.mem_filter, Nat.mem_primeFactors]
        constructor
        · rintro ⟨⟨hpr, hpd, h0⟩, hpWp⟩
          have hcop2 : Nat.Coprime p (2 ^ varpi) := Nat.Coprime.pow_right _
            ((Nat.coprime_primes hpr Nat.prime_two).mpr (fun h => Nat.not_odd_iff_even.mpr even_two (h ▸ (hWp p hpWp).2.1)))
          exact ⟨⟨hpr, hcop2.dvd_of_dvd_mul_left hpd, right_ne_zero_of_mul h0⟩, hpWp⟩
        · rintro ⟨⟨hpr, hpd', hd'0⟩, hpWp⟩
          exact ⟨⟨hpr, dvd_mul_of_dvd_right hpd' _, mul_ne_zero (pow_ne_zero _ (by norm_num)) hd'0⟩, hpWp⟩
      rw [hpf_eq] at hinU
      exact Finset.mem_filter.mpr ⟨hd'R, hv, hgood.1, hgood.2, hinU⟩
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun d' : ℕ => rhoFn d' / (d' : ℝ)) hsub1
      (fun d' _ _ => div_nonneg (by linarith [rhoFn_ge_one d']) (Nat.cast_nonneg d'))
    have h2 : ∑ d' ∈ SU.filter (fun d' => ¬ (¬ Squarefree d' ∨ 2 ∣ d')), rhoFn d' / (d' : ℝ) ≤
        (∑ d' ∈ (Finset.range (N + 1)).filter validD', (rhoFn d' - 1) / (d' : ℝ)) +
        (∑ d' ∈ (Finset.range (N + 1)).filter
          (fun d' => validD' d' ∧ Squarefree d' ∧ ¬ 2 ∣ d' ∧ (d'.primeFactors.filter (fun p => p ∈ Wp)).card ≥ k),
          (1 : ℝ) / (d' : ℝ)) := by
      have heq : ∀ d', rhoFn d' / (d' : ℝ) = (rhoFn d' - 1) / (d' : ℝ) + (1 : ℝ) / (d' : ℝ) := fun d' => by ring
      simp_rw [heq, Finset.sum_add_distrib]
      have hsubV : SU.filter (fun d' => ¬ (¬ Squarefree d' ∨ 2 ∣ d')) ⊆ (Finset.range (N + 1)).filter validD' :=
        fun d' hd' => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hd').1).1,
          (Finset.mem_filter.mp (Finset.mem_filter.mp hd').1).2.2⟩
      have ha := Finset.sum_le_sum_of_subset_of_nonneg (f := fun d' : ℕ => (rhoFn d' - 1) / (d' : ℝ)) hsubV
        (fun d' _ _ => div_nonneg (by linarith [rhoFn_ge_one d']) (Nat.cast_nonneg d'))
      have hb := Finset.sum_le_sum_of_subset_of_nonneg (f := fun d' : ℕ => (1 : ℝ) / (d' : ℝ)) hsub2 (fun _ _ _ => by positivity)
      linarith
    linarith
  have hsq_U := helper_sqfree_upper (r' := r') (N := N) (Pall := Pall) (fun A => (A.filter (fun p => p ∈ Wp)).card ≥ k)
  dsimp only at hsq_U
  have hU_sum_eq : ∑ A ∈ (Pall.powersetCard r').filter (fun A => (A.filter (fun p => p ∈ Wp)).card ≥ k),
      ∏ p ∈ A, (1 : ℝ) / (p : ℝ) = ∑ i ∈ Finset.Icc k r', elemSym i Wp * elemSym (r' - i) Sout := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Pall.powersetCard r').filter (fun A => (A.filter (fun p => p ∈ Wp)).card ≥ k))
      (t := Finset.Icc k r') (g := fun A => (A.filter (fun p => p ∈ Wp)).card)
      (fun A hA => by
        obtain ⟨hAp, hge⟩ := Finset.mem_filter.mp hA
        exact Finset.mem_Icc.mpr ⟨hge, (Finset.card_filter_le A _).trans_eq (Finset.mem_powersetCard.mp hAp).2⟩)
      (fun A => ∏ p ∈ A, (1 : ℝ) / (p : ℝ))
    rw [← hfib]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hik, hir'⟩ := Finset.mem_Icc.mp hi
    rw [← elemSym_union_split Finset.disjoint_sdiff r' i hir', Finset.union_sdiff_of_subset hWp_sub_Pall]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext A; simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, by omega⟩, h3⟩⟩
  have hU_approx : ∑ i ∈ Finset.Icc k r', elemSym i Wp * elemSym (r' - i) Sout ≤
      beta * (L2 ^ r' / (r'.factorial : ℝ)) +
      ((r' + 1 : ℕ) : ℝ) * (10 * ((r + 2 : ℕ) : ℝ) * (2 : ℝ) ^ r' * (AcConst r C0 + 1) * L2 ^ (r' - 1) * Real.log L2) := by
    have hpt : ∀ i ∈ Finset.Icc k r',
        elemSym i Wp * elemSym (r' - i) Sout ≤
        (Nat.choose r' i : ℝ) * γ ^ i * (1 - γ) ^ (r' - i) * (L2 ^ r' / (r'.factorial : ℝ)) +
        10 * ((r + 2 : ℕ) : ℝ) * (2 : ℝ) ^ r' * (AcConst r C0 + 1) * L2 ^ (r' - 1) * Real.log L2 := by
      intro i hi
      have hWp_Ac : |(∑ p ∈ Wp, (1 : ℝ) / (p : ℝ)) - γ * L2| ≤ AcConst r C0 * Real.log L2 :=
        hWp_sum.trans (mul_le_mul_of_nonneg_right (by
          have : 0 ≤ Real.log ((r + 2 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ r + 2 by omega))
          unfold AcConst; linarith) hlogL2_pos.le)
      have ha := helper_prod_elem_approx hr'1 (by omega) hC0 hL2_pos hlogL2_10 hAc_log Wp Sout γ (1 - γ) i
        hWp_pr hSout_pr hγ0 (by linarith) (by linarith) (by linarith) (Finset.mem_Icc.mp hi).2 hWp_Ac hSout_sum
      linarith [(abs_le.mp ha).2]
    have hs := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul] at hs
    have hc : ((Finset.Icc k r').card : ℝ) ≤ ((r' + 1 : ℕ) : ℝ) := by
      rw [Nat.card_Icc]; exact_mod_cast (show r' + 1 - k ≤ r' + 1 by omega)
    have hAc0 : 0 ≤ AcConst r C0 + 1 := by linarith [AcConst_pos r hC0]
    have h2 := mul_le_mul_of_nonneg_right hc
      (show 0 ≤ 10 * ((r + 2 : ℕ) : ℝ) * (2 : ℝ) ^ r' * (AcConst r C0 + 1) * L2 ^ (r' - 1) * Real.log L2 by positivity)
    dsimp [beta]; linarith
  have herr_bud := helper_err_budget (r := r) (r' := r') (by omega) hσ0 hσ1 hC0 hL2_pos hlogL2_pos
  have herr_U : 4 * (2 : ℝ) ^ (2 * r') * L2 ^ (r' - 1) + 6 * (2 : ℝ) ^ (2 * r') * L2 ^ (r' - 1) +
      ((r' + 1 : ℕ) : ℝ) * (10 * ((r + 2 : ℕ) : ℝ) * (2 : ℝ) ^ r' * (AcConst r C0 + 1) * L2 ^ (r' - 1) * Real.log L2) ≤ err := by
    have hr1 : (1 : ℝ) ≤ ((r + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ r + 2 by omega)
    have hr1_le : ((r' + 1 : ℕ) : ℝ) ≤ ((r + 2 : ℕ) : ℝ) := by exact_mod_cast (show r' + 1 ≤ r + 2 by omega)
    have hr3 : ((r + 2 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ) ≤ ((r + 2 : ℕ) : ℝ) ^ 3 := by
      have hsq_nn : 0 ≤ ((r + 2 : ℕ) : ℝ) ^ 2 := sq_nonneg _
      have hm := mul_le_mul_of_nonneg_left hr1 hsq_nn
      calc ((r + 2 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ) = ((r + 2 : ℕ) : ℝ) ^ 2 * 1 := by ring
        _ ≤ ((r + 2 : ℕ) : ℝ) ^ 2 * ((r + 2 : ℕ) : ℝ) := hm
        _ = ((r + 2 : ℕ) : ℝ) ^ 3 := by ring
    have hAc0 : 0 ≤ AcConst r C0 + 1 := add_nonneg (AcConst_pos r hC0).le zero_le_one
    have hL2p_nn : 0 ≤ L2 ^ (r' - 1) := pow_nonneg hL2_pos.le _
    have h2p_nn : 0 ≤ (2 : ℝ) ^ (2 * r' + 2) := by positivity
    have hr3_nn : 0 ≤ ((r + 2 : ℕ) : ℝ) ^ 3 := by positivity
    have h2le1 : (2 : ℝ) ^ r' ≤ (2 : ℝ) ^ (2 * r' + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2le2 : (2 : ℝ) ^ (2 * r') ≤ (2 : ℝ) ^ (2 * r' + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hA : 10 * (2 : ℝ) ^ (2 * r') * L2 ^ (r' - 1) ≤
        10 * (2 : ℝ) ^ (2 * r' + 2) * ((r + 2 : ℕ) : ℝ) ^ 3 * (AcConst r C0 + 1) * L2 ^ (r' - 1) * Real.log L2 := by
      have h1' : (1 : ℝ) ≤ ((r + 2 : ℕ) : ℝ) ^ 3 * (AcConst r C0 + 1) :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hr1) (by linarith only [AcConst_pos r hC0])
      have h2' : 10 * (2 : ℝ) ^ (2 * r') ≤ 10 * (2 : ℝ) ^ (2 * r' + 2) * (((r + 2 : ℕ) : ℝ) ^ 3 * (AcConst r C0 + 1)) := by
        have := mul_le_mul h2le2 h1' (by norm_num) h2p_nn; linarith
      have h3' := mul_le_mul_of_nonneg_right h2' hL2p_nn
      have hposA : 0 ≤ 10 * (2 : ℝ) ^ (2 * r' + 2) * (((r + 2 : ℕ) : ℝ) ^ 3 * (AcConst r C0 + 1)) * L2 ^ (r' - 1) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h2p_nn) (mul_nonneg hr3_nn hAc0)) hL2p_nn
      have h4' := le_mul_of_one_le_right hposA (by linarith : (1 : ℝ) ≤ Real.log L2)
      linarith
    have hB : ((r' + 1 : ℕ) : ℝ) * (10 * ((r + 2 : ℕ) : ℝ) * (2 : ℝ) ^ r' * (AcConst r C0 + 1) * L2 ^ (r' - 1) * Real.log L2) ≤
        10 * (2 : ℝ) ^ (2 * r' + 2) * ((r + 2 : ℕ) : ℝ) ^ 3 * (AcConst r C0 + 1) * L2 ^ (r' - 1) * Real.log L2 := by
      have h1' := mul_le_mul ((mul_le_mul_of_nonneg_right hr1_le (by positivity)).trans hr3) h2le1 (by positivity) (by positivity)
      have hposB : 0 ≤ 10 * (AcConst r C0 + 1) * L2 ^ (r' - 1) * Real.log L2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hAc0) hL2p_nn) hlogL2_pos.le
      have h2' := mul_le_mul_of_nonneg_right h1' hposB
      linarith
    have herr_nn : 0 ≤ err := by dsimp [err]; have := KConst_pos r hσ0 hσ1 hC0; positivity
    dsimp [err] at herr_bud ⊢; linarith
  have h1v : (1 / (2 : ℝ) ^ varpi) ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  have herr_nn : 0 ≤ err := by dsimp [err]; have := KConst_pos r hσ0 hσ1 hC0; positivity
  have hbad_err' : ∑ d' ∈ (Finset.range (N + 1)).filter (fun d' => validD' d' ∧ (¬ Squarefree d' ∨ 2 ∣ d')),
      rhoFn d' / (d' : ℝ) ≤ 4 * (2 : ℝ) ^ (2 * r') * L2 ^ (r' - 1) := hbad_err
  have hrho_err' : ∑ d' ∈ (Finset.range (N + 1)).filter validD', (rhoFn d' - 1) / (d' : ℝ) ≤
      6 * (2 : ℝ) ^ (2 * r') * L2 ^ (r' - 1) := hrho_err
  have hsq_U' : ∑ d' ∈ (Finset.range (N + 1)).filter
      (fun d' => validD' d' ∧ Squarefree d' ∧ ¬ 2 ∣ d' ∧ (d'.primeFactors.filter (fun p => p ∈ Wp)).card ≥ k),
      (1 : ℝ) / (d' : ℝ) ≤
      ∑ A ∈ (Pall.powersetCard r').filter (fun A => (A.filter (fun p => p ∈ Wp)).card ≥ k), ∏ p ∈ A, (1 : ℝ) / (p : ℝ) := by
    convert hsq_U using 2 <;> (ext u; simp [Finset.mem_filter, validD', P2])
  have hsum_bd : ∑ d' ∈ (Finset.range (N + 1)).filter
      (fun d' : ℕ => 2 ^ varpi * d' ∈ (Finset.range (N + 1)).filter (fun d => inUDef k Wp d) ∧ validD' d'),
      rhoFn d' / (d' : ℝ) ≤ beta * (L2 ^ r' / (r'.factorial : ℝ)) + err := by
    linarith only [hsplit_U, hbad_err', hrho_err', hsq_U', hU_sum_eq, hU_approx, herr_U]
  have htot := hred.trans (mul_le_mul_of_nonneg_left hsum_bd (by positivity))
  have he1 : (1 / (2 : ℝ) ^ varpi) * err ≤ err := mul_le_of_le_one_left herr_nn h1v
  dsimp [main]
  linarith [htot, he1, show (1 / (2 : ℝ) ^ varpi) * (beta * (L2 ^ r' / (r'.factorial : ℝ)) + err) =
    beta * ((1 / (2 : ℝ) ^ varpi) * L2 ^ r' / (r'.factorial : ℝ)) + (1 / (2 : ℝ) ^ varpi) * err by ring]

lemma nat_choose_mul_sub (n i : ℕ) (hlt : i < n) :
    (n - i) * Nat.choose n i = n * Nat.choose (n - 1) i := by
  have h1 : Nat.choose n i * (i.factorial * (n - i).factorial) = n.factorial := by
    rw [← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial hlt.le
  have h2 : Nat.choose (n - 1) i * (i.factorial * (n - 1 - i).factorial) = (n - 1).factorial := by
    rw [← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial (by omega)
  have hf1 : n.factorial = n * (n - 1).factorial := by
    cases n with | zero => omega | succ m => simp [Nat.factorial_succ]
  have hf2 : (n - i).factorial = (n - i) * (n - 1 - i).factorial := by
    have hsub : n - i = (n - 1 - i) + 1 := by omega
    rw [hsub, Nat.factorial_succ]
  apply Nat.eq_of_mul_eq_mul_right (mul_pos (Nat.factorial_pos i) (Nat.factorial_pos (n - 1 - i)))
  calc (n - i) * Nat.choose n i * (i.factorial * (n - 1 - i).factorial)
        = Nat.choose n i * (i.factorial * ((n - i) * (n - 1 - i).factorial)) := by ring
      _ = Nat.choose n i * (i.factorial * (n - i).factorial) := by rw [← hf2]
      _ = n.factorial := h1
      _ = n * (n - 1).factorial := hf1
      _ = n * (Nat.choose (n - 1) i * (i.factorial * (n - 1 - i).factorial)) := by rw [h2]
      _ = n * Nat.choose (n - 1) i * (i.factorial * (n - 1 - i).factorial) := by ring

lemma binom_shift_lower (r' k : ℕ) {γ δ0 : ℝ} (hr'1 : 1 ≤ r') (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / 2)
    (hδ0 : 0 < δ0) (hδ1 : δ0 ≤ 1 / 4) :
    (∑ i ∈ Finset.Icc k r', (Nat.choose r' i : ℝ) * γ ^ i * (1 - γ) ^ (r' - i)) - (r' : ℝ) * δ0 ≤
      ∑ i ∈ Finset.Icc k r', (Nat.choose r' i : ℝ) * γ ^ i * (1 - δ0 - γ) ^ (r' - i) := by
  have hterm : ∀ i ∈ Finset.Icc k r',
      (Nat.choose r' i : ℝ) * γ ^ i * (1 - γ) ^ (r' - i) -
      ((r' - i : ℕ) : ℝ) * δ0 * ((Nat.choose r' i : ℝ) * γ ^ i * (1 - γ) ^ (r' - i - 1)) ≤
      (Nat.choose r' i : ℝ) * γ ^ i * (1 - δ0 - γ) ^ (r' - i) := by
    intro i _
    have hb := sub_rpow_bernoulli (r' - i) (1 - γ) δ0 (by linarith) hδ0.le (by linarith)
    rw [show (1 - γ) - δ0 = 1 - δ0 - γ by ring] at hb
    have hm := mul_le_mul_of_nonneg_left hb (show 0 ≤ (Nat.choose r' i : ℝ) * γ ^ i by positivity)
    linarith
  have hs := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib] at hs
  have herr_sum : ∑ i ∈ Finset.Icc k r',
      ((r' - i : ℕ) : ℝ) * δ0 * ((Nat.choose r' i : ℝ) * γ ^ i * (1 - γ) ^ (r' - i - 1)) ≤ (r' : ℝ) * δ0 := by
    have hrew : ∀ i ∈ Finset.Icc k r',
        ((r' - i : ℕ) : ℝ) * δ0 * ((Nat.choose r' i : ℝ) * γ ^ i * (1 - γ) ^ (r' - i - 1)) =
        if i ≠ r' then (r' : ℝ) * δ0 * ((Nat.choose (r' - 1) i : ℝ) * γ ^ i * (1 - γ) ^ (r' - 1 - i)) else 0 := by
      intro i hi
      have hir' := (Finset.mem_Icc.mp hi).2
      by_cases heq : i = r'
      · subst heq; simp
      · rw [ite_eq_left heq]
        have hlt : i < r' := lt_of_le_of_ne hir' heq
        have hch : (r' - i) * Nat.choose r' i = r' * Nat.choose (r' - 1) i := nat_choose_mul_sub r' i hlt
        have hchR : ((r' - i : ℕ) : ℝ) * (Nat.choose r' i : ℝ) = (r' : ℝ) * (Nat.choose (r' - 1) i : ℝ) := by exact_mod_cast hch
        rw [show r' - i - 1 = r' - 1 - i by omega]
        calc ((r' - i : ℕ) : ℝ) * δ0 * ((Nat.choose r' i : ℝ) * γ ^ i * (1 - γ) ^ (r' - 1 - i))
              = (((r' - i : ℕ) : ℝ) * (Nat.choose r' i : ℝ)) * (δ0 * γ ^ i * (1 - γ) ^ (r' - 1 - i)) := by ring
            _ = ((r' : ℝ) * (Nat.choose (r' - 1) i : ℝ)) * (δ0 * γ ^ i * (1 - γ) ^ (r' - 1 - i)) := by rw [hchR]
            _ = _ := by ring
    rw [Finset.sum_congr rfl hrew, ← Finset.sum_filter]
    have hsub_rng : (Finset.Icc k r').filter (fun i => i ≠ r') ⊆ Finset.range ((r' - 1) + 1) := by
      intro i hi; obtain ⟨hiI, hne⟩ := Finset.mem_filter.mp hi
      have := (Finset.mem_Icc.mp hiI).2; rw [Finset.mem_range]; omega
    have h1γ : 0 ≤ 1 - γ := by linarith
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun i : ℕ => (r' : ℝ) * δ0 * ((Nat.choose (r' - 1) i : ℝ) * γ ^ i * (1 - γ) ^ (r' - 1 - i)))
      hsub_rng (fun _ _ _ => by positivity)
    have hbin : ∑ i ∈ Finset.range ((r' - 1) + 1), (Nat.choose (r' - 1) i : ℝ) * γ ^ i * (1 - γ) ^ (r' - 1 - i) = 1 := by
      have h := add_pow γ (1 - γ) (r' - 1)
      rw [add_sub_cancel, one_pow] at h
      exact (Finset.sum_congr rfl fun _ _ => by ring).trans h.symm
    refine h1.trans_eq ?_
    rw [← Finset.mul_sum, hbin, mul_one]
  linarith

lemma helper_ineq2 {r k : ℕ} {δ0 σ0 C0 x γ : ℝ} {b : ℤ} {W Wp : Finset ℕ}
    (hk : 1 ≤ k) (hδ0 : 0 < δ0) (hδ1 : δ0 ≤ 1 / 4) (hσ0 : 0 < σ0) (hσ1 : σ0 ≤ 1 / 5) (hC0 : 1 ≤ C0)
    (hx : X0Const r σ0 C0 ≤ x) (hb0 : b ≠ 0) (hbx : (b.natAbs : ℝ) ≤ x)
    (hW : ∀ p ∈ W, Nat.Prime p ∧ Odd p ∧ ¬ ((p : ℤ) ∣ b) ∧ (Real.log x) ^ 3 < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp ((Real.log x) ^ (1 / 2 : ℝ)))
    (hWp : ∀ p ∈ Wp, Nat.Prime p ∧ Odd p ∧ ¬ ((p : ℤ) ∣ b) ∧ (Real.log x) ^ 3 < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp ((Real.log x) ^ (1 / 2 : ℝ)))
    (hWWp : W ⊆ Wp)
    (hWpDiff : (∑ p ∈ Wp.filter (fun p => p ∉ W), (1 : ℝ) / (p : ℝ)) ≤ C0 * Real.log (Real.log (Real.log x)))
    (hvr : varpiDef b ≤ r) (hr'1 : 1 ≤ r - varpiDef b) (hkr' : k ≤ r - varpiDef b)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / 2)
    (hWsum : |(∑ p ∈ W, (1 : ℝ) / (p : ℝ)) - γ * Real.log (Real.log x)| ≤ C0 * Real.log (Real.log (Real.log x))) :
    let L := Real.log x
    let L2 := Real.log L
    let varpi := varpiDef b
    let r' := r - varpi
    let main := (1 / (2 : ℝ) ^ varpi) * L2 ^ r' / (r'.factorial : ℝ)
    let err := KConst r σ0 C0 * L2 ^ (r' - 1) * Real.log L2
    let beta := ∑ i ∈ Finset.Icc k r', (Nat.choose r' i : ℝ) * γ ^ i * (1 - γ) ^ (r' - i)
    (beta - (r : ℝ) * δ0) * main - err ≤
      MrDef r b ((Finset.range (⌊Real.exp (L ^ (1 - δ0))⌋₊ + 1)).filter (fun d => inGDef k W Wp d)) := by
  intro L L2 varpi r' main err beta
  let N := ⌊x⌋₊
  let Pall := (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ Odd p ∧ ¬ ((p : ℤ) ∣ b))
  obtain ⟨hxpos, hx_e100, hx_1000, _, hL_ge, hL_1000, hL_pos,
    _, _, _, hL2_pos, hlogL2_10, hlogL2_pos, _, _, _, _⟩ := scale_facts (r := r) hσ0 hσ1 hC0 hx
  have hWp_sub_Pall : Wp ⊆ Pall := fun p hp => by
    obtain ⟨hpr, hodd, hndvd, _, hle⟩ := hWp p hp
    have hsqrtL : L ^ (1 / 2 : ℝ) ≤ L := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ L) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, Nat.le_floor (hle.trans ((Real.exp_le_exp.mpr hsqrtL).trans_eq (Real.exp_log hxpos)))⟩, hpr, hodd, hndvd⟩
  have hWp_sum : |(∑ p ∈ Wp, (1 : ℝ) / (p : ℝ)) - γ * L2| ≤ 2 * C0 * Real.log L2 := by
    have hsd : ∑ p ∈ Wp, (1 : ℝ) / (p : ℝ) - ∑ p ∈ W, (1 : ℝ) / (p : ℝ) = ∑ p ∈ Wp.filter (fun p => p ∉ W), (1 : ℝ) / (p : ℝ) := by
      have h1 := Finset.sum_sdiff hWWp (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
      have h2 : Wp \ W = Wp.filter (fun p => p ∉ W) := by ext p; simp [Finset.mem_sdiff, Finset.mem_filter]
      rw [h2] at h1; linarith
    have hnn : 0 ≤ ∑ p ∈ Wp.filter (fun p => p ∉ W), (1 : ℝ) / (p : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
    rw [abs_le] at hWsum ⊢; constructor <;> linarith
  have hL_ge3 : ((1000 * ((r + 2 : ℕ) : ℝ)) ^ (4 : ℕ)) ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL_ge
  have hlogr0 : 0 ≤ Real.log ((r + 2 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ r + 2 by omega))
  have hrr : (r' : ℝ) ≤ ((r + 2 : ℕ) : ℝ) := by exact_mod_cast (show r' ≤ r + 2 by omega)
  have herr_nn : 0 ≤ err := by dsimp [err]; have := KConst_pos r hσ0 hσ1 hC0; positivity
  let M2 := ⌊Real.exp (L ^ (1 - δ0))⌋₊
  let y2 : ℝ := Real.exp (L ^ (1 - δ0) / (2 * ((r' : ℝ) + 1)))
  have hL_1δ_ge : L ^ (3 / 4 : ℝ) ≤ L ^ (1 - δ0) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hL_1δ_le : L ^ (1 - δ0) ≤ L := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith : 1 - δ0 ≤ 1)
  have hWle_y2 : Real.exp (L ^ (1 / 2 : ℝ)) ≤ y2 := by
    apply Real.exp_le_exp.mpr
    have hL14 : 1000 * ((r + 2 : ℕ) : ℝ) ≤ L ^ (1 / 4 : ℝ) := by
      have h1' := Real.rpow_le_rpow (by positivity) hL_ge3 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1'
      simpa using h1'
    have hprod : L ^ (1 / 2 : ℝ) * L ^ (1 / 4 : ℝ) = L ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hL_pos]; congr 1; norm_num
    have hrr2 : 2 * ((r' : ℝ) + 1) ≤ 2 * ((r + 2 : ℕ) : ℝ) := by
      have : (r' : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show r' ≤ r by omega)
      push_cast; linarith
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ((r' : ℝ) + 1))]
    nlinarith [Real.rpow_pos_of_pos hL_pos (1 / 2 : ℝ)]
  have hy2_ge100 : 100 ≤ y2 := by
    have h2 : (10 : ℝ) ≤ L ^ (1 / 2 : ℝ) := by rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) hL_pos.le]; linarith
    exact (exp10_ge_100.trans (Real.exp_le_exp.mpr h2)).trans hWle_y2
  have hy2_le_x : y2 ≤ x :=
    (Real.exp_le_exp.mpr ((div_le_self (by positivity) (by linarith [show (1 : ℝ) ≤ (r' : ℝ) by exact_mod_cast hr'1])).trans hL_1δ_le)).trans_eq (Real.exp_log hxpos)
  have h2y2_M2 : 2 * y2 ^ r' ≤ (M2 : ℝ) := by
    have hy2r : y2 ^ r' = Real.exp ((r' : ℝ) * (L ^ (1 - δ0) / (2 * ((r' : ℝ) + 1)))) := by dsimp [y2]; rw [← Real.exp_nat_mul]
    have hhalf : (r' : ℝ) * (L ^ (1 - δ0) / (2 * ((r' : ℝ) + 1))) ≤ L ^ (1 - δ0) / 2 := by
      have h1 : (r' : ℝ) / ((r' : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      have h2 : L ^ (1 - δ0) / 2 * ((r' : ℝ) / ((r' : ℝ) + 1)) ≤ L ^ (1 - δ0) / 2 :=
        mul_le_of_le_one_right (by positivity) h1
      have hrw : (r' : ℝ) * (L ^ (1 - δ0) / (2 * ((r' : ℝ) + 1))) = L ^ (1 - δ0) / 2 * ((r' : ℝ) / ((r' : ℝ) + 1)) := by field_simp
      linarith
    have hbig : 10 ≤ L ^ (1 - δ0) / 2 := by
      have h1 : (20 : ℝ) ≤ L ^ (1 / 2 : ℝ) := by rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) hL_pos.le]; linarith
      have h2 : L ^ (1 / 2 : ℝ) ≤ L ^ (1 - δ0) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      linarith
    have h4 : (4 : ℝ) ≤ Real.exp (L ^ (1 - δ0) / 2) := (by linarith [exp10_ge_100] : (4 : ℝ) ≤ Real.exp 10).trans (Real.exp_le_exp.mpr hbig)
    have h2y_le : 2 * y2 ^ r' + 1 ≤ Real.exp (L ^ (1 - δ0)) := by
      rw [hy2r]
      have h1 := Real.exp_le_exp.mpr hhalf
      have heq : Real.exp (L ^ (1 - δ0) / 2) * Real.exp (L ^ (1 - δ0) / 2) = Real.exp (L ^ (1 - δ0)) := by rw [← Real.exp_add]; ring_nf
      nlinarith [Real.exp_pos (L ^ (1 - δ0) / 2)]
    linarith [Nat.lt_floor_add_one (Real.exp (L ^ (1 - δ0)))]
  have hS2_y2 : |(∑ p ∈ Pall.filter (fun p => p ≤ ⌊y2⌋₊) \ Wp, (1 : ℝ) / (p : ℝ)) - (1 - δ0 - γ) * L2| ≤
      AcConst r C0 * Real.log L2 := by
    let Py2 := Pall.filter (fun p => p ≤ ⌊y2⌋₊)
    have hWp_sub_Py2 : Wp ⊆ Py2 := fun p hp => Finset.mem_filter.mpr ⟨hWp_sub_Pall hp, Nat.le_floor ((hWp p hp).2.2.2.2.trans hWle_y2)⟩
    have hsd : ∑ p ∈ Py2 \ Wp, (1 : ℝ) / (p : ℝ) = (∑ p ∈ Py2, (1 : ℝ) / (p : ℝ)) - (∑ p ∈ Wp, (1 : ℝ) / (p : ℝ)) := by
      have := Finset.sum_sdiff hWp_sub_Py2 (f := fun p : ℕ => (1 : ℝ) / (p : ℝ)); linarith
    change |(∑ p ∈ Py2 \ Wp, (1 : ℝ) / (p : ℝ)) - (1 - δ0 - γ) * L2| ≤ AcConst r C0 * Real.log L2
    rw [hsd]
    have hll_y2 : |Real.log (Real.log y2) - (1 - δ0) * L2| ≤ Real.log ((r + 2 : ℕ) : ℝ) + 2 := by
      have hly2 : Real.log y2 = L ^ (1 - δ0) / (2 * ((r' : ℝ) + 1)) := by dsimp [y2]; rw [Real.log_exp]
      rw [hly2, Real.log_div (by positivity) (by positivity), Real.log_rpow hL_pos]
      have h1 : 0 ≤ Real.log (2 * ((r' : ℝ) + 1)) := Real.log_nonneg (by linarith [show (1 : ℝ) ≤ (r' : ℝ) by exact_mod_cast hr'1])
      have h2 : Real.log (2 * ((r' : ℝ) + 1)) ≤ Real.log 2 + Real.log ((r + 2 : ℕ) : ℝ) := by
        rw [Real.log_mul (by norm_num) (by positivity)]
        gcongr; exact_mod_cast (show r' + 1 ≤ r + 2 by omega)
      have hlog2 : Real.log 2 ≤ 2 := by linarith [Real.log_two_lt_d9]
      dsimp [L2]; rw [abs_le]; constructor <;> linarith
    have h1 := helper_Pall_Py_sum hb0 hx_e100 hbx y2 hy2_ge100 hy2_le_x
    rw [abs_le] at h1 hll_y2 hWp_sum ⊢
    have hbd := helper_AcConst_sum_le (r := r) hC0 hlogL2_10
    constructor <;> linarith
  have hGlo := helper_G_lower_gen hk hσ0 hσ1 hC0 hx hb0 hbx hW hWp hWWp hvr hr'1 hkr' hγ0 hγ1 hWsum
    hy2_ge100 hWle_y2 hy2_le_x h2y2_M2 (by linarith) (by linarith) hS2_y2
  have hbinom_lo : beta - (r : ℝ) * δ0 ≤
      ∑ i ∈ Finset.Icc k r', (Nat.choose r' i : ℝ) * γ ^ i * (1 - δ0 - γ) ^ (r' - i) := by
    have h1 := binom_shift_lower r' k hr'1 hγ0 hγ1 hδ0 hδ1
    have hr'r : (r' : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show r' ≤ r by omega)
    have h2 : (r' : ℝ) * δ0 ≤ (r : ℝ) * δ0 := mul_le_mul_of_nonneg_right hr'r hδ0.le
    dsimp [beta]; linarith only [h1, h2]
  have hmain_nn : 0 ≤ main := by dsimp [main]; positivity
  linarith [hGlo, mul_le_mul_of_nonneg_right hbinom_lo hmain_nn]

lemma helper_ineq4 {r k : ℕ} {σ0 C0 x γ : ℝ} {b : ℤ} {W Wp : Finset ℕ}
    (hk : 1 ≤ k) (hσ0 : 0 < σ0) (hσ1 : σ0 ≤ 1 / 5) (hC0 : 1 ≤ C0)
    (hx : X0Const r σ0 C0 ≤ x) (hb0 : b ≠ 0) (hbx : (b.natAbs : ℝ) ≤ x)
    (hW : ∀ p ∈ W, Nat.Prime p ∧ Odd p ∧ ¬ ((p : ℤ) ∣ b) ∧ (Real.log x) ^ 3 < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp ((Real.log x) ^ (1 / 2 : ℝ)))
    (hWp : ∀ p ∈ Wp, Nat.Prime p ∧ Odd p ∧ ¬ ((p : ℤ) ∣ b) ∧ (Real.log x) ^ 3 < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp ((Real.log x) ^ (1 / 2 : ℝ)))
    (hWWp : W ⊆ Wp)
    (hWpDiff : (∑ p ∈ Wp.filter (fun p => p ∉ W), (1 : ℝ) / (p : ℝ)) ≤ C0 * Real.log (Real.log (Real.log x)))
    (hvr : varpiDef b ≤ r) (hr'1 : 1 ≤ r - varpiDef b) (hkr' : k ≤ r - varpiDef b)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / 2)
    (hWsum : |(∑ p ∈ W, (1 : ℝ) / (p : ℝ)) - γ * Real.log (Real.log x)| ≤ C0 * Real.log (Real.log (Real.log x)))
    (hMr_upper : MrDef r b (Finset.range (⌊x⌋₊ + 1)) ≤
      (1 / (2 : ℝ) ^ varpiDef b) * (Real.log (Real.log x)) ^ (r - varpiDef b) / ((r - varpiDef b).factorial : ℝ) +
        KConst r σ0 C0 * (Real.log (Real.log x)) ^ (r - varpiDef b - 1) * Real.log (Real.log (Real.log x)) / 4) :
    let L := Real.log x
    let L2 := Real.log L
    let varpi := varpiDef b
    let r' := r - varpi
    let main := (1 / (2 : ℝ) ^ varpi) * L2 ^ r' / (r'.factorial : ℝ)
    let err := KConst r σ0 C0 * L2 ^ (r' - 1) * Real.log L2
    let beta := ∑ i ∈ Finset.Icc k r', (Nat.choose r' i : ℝ) * γ ^ i * (1 - γ) ^ (r' - i)
    MrDef r b ((Finset.range (⌊x⌋₊ + 1)).filter (fun d => ¬ inGDef k W Wp d)) ≤ (1 - beta) * main + err := by
  intro L L2 varpi r' main err beta
  let N := ⌊x⌋₊
  let Pall := (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ Odd p ∧ ¬ ((p : ℤ) ∣ b))
  obtain ⟨hxpos, hx_e100, hx_1000, _, hL_ge, hL_1000, hL_pos,
    _, _, _, hL2_pos, hlogL2_10, hlogL2_pos, _, _, _, _⟩ := scale_facts (r := r) hσ0 hσ1 hC0 hx
  have hWp_sub_Pall : Wp ⊆ Pall := fun p hp => by
    obtain ⟨hpr, hodd, hndvd, _, hle⟩ := hWp p hp
    have hsqrtL : L ^ (1 / 2 : ℝ) ≤ L := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ L) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, Nat.le_floor (hle.trans ((Real.exp_le_exp.mpr hsqrtL).trans_eq (Real.exp_log hxpos)))⟩, hpr, hodd, hndvd⟩
  have hWp_sum : |(∑ p ∈ Wp, (1 : ℝ) / (p : ℝ)) - γ * L2| ≤ 2 * C0 * Real.log L2 := by
    have hsd : ∑ p ∈ Wp, (1 : ℝ) / (p : ℝ) - ∑ p ∈ W, (1 : ℝ) / (p : ℝ) = ∑ p ∈ Wp.filter (fun p => p ∉ W), (1 : ℝ) / (p : ℝ) := by
      have h1 := Finset.sum_sdiff hWWp (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
      have h2 : Wp \ W = Wp.filter (fun p => p ∉ W) := by ext p; simp [Finset.mem_sdiff, Finset.mem_filter]
      rw [h2] at h1; linarith
    have hnn : 0 ≤ ∑ p ∈ Wp.filter (fun p => p ∉ W), (1 : ℝ) / (p : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
    rw [abs_le] at hWsum ⊢; constructor <;> linarith
  have hL_ge3 : ((1000 * ((r + 2 : ℕ) : ℝ)) ^ (4 : ℕ)) ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL_ge
  have hrr : (r' : ℝ) ≤ ((r + 2 : ℕ) : ℝ) := by exact_mod_cast (show r' ≤ r + 2 by omega)
  have herr_nn : 0 ≤ err := by dsimp [err]; have := KConst_pos r hσ0 hσ1 hC0; positivity
  let y1 : ℝ := (x / 4) ^ (1 / (r' : ℝ))
  have hx4_pos : 0 < x / 4 := by linarith
  have hlogx4_lo : L / 2 ≤ Real.log (x / 4) := by
    rw [Real.log_div hxpos.ne' (by norm_num)]
    have : Real.log 4 ≤ 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num; linarith [Real.log_two_lt_d9]
    linarith
  have hWle_y1 : Real.exp (L ^ (1 / 2 : ℝ)) ≤ y1 := by
    have h1 : L ^ (1 / 2 : ℝ) ≤ Real.log (x / 4) / (r' : ℝ) := by
      have hL12 : (1000 * ((r + 2 : ℕ) : ℝ)) ≤ L ^ (1 / 2 : ℝ) := by
        have h1' := Real.rpow_le_rpow (by positivity) hL_ge3 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1'
        have h2' : (1000 * ((r + 2 : ℕ) : ℝ)) ≤ (1000 * ((r + 2 : ℕ) : ℝ)) ^ ((4 : ℝ) * (1 / 2)) := by
          norm_num; nlinarith [show (1 : ℝ) ≤ ((r + 2 : ℕ) : ℝ) by exact_mod_cast (show 1 ≤ r + 2 by omega)]
        linarith
      have hsq : L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) = L := by rw [← Real.rpow_add hL_pos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (r' : ℝ))]
      nlinarith [Real.rpow_pos_of_pos hL_pos (1 / 2 : ℝ)]
    have h2 : Real.exp (Real.log (x / 4) / (r' : ℝ)) = y1 := by dsimp [y1]; rw [Real.rpow_def_of_pos hx4_pos]; ring_nf
    exact (Real.exp_le_exp.mpr h1).trans_eq h2
  have hy1_ge100 : 100 ≤ y1 := by
    have h2 : (10 : ℝ) ≤ L ^ (1 / 2 : ℝ) := by rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) hL_pos.le]; linarith
    exact (exp10_ge_100.trans (Real.exp_le_exp.mpr h2)).trans hWle_y1
  have hy1_le_x : y1 ≤ x := by
    have hexp1 : 1 / (r' : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hr'1) (by positivity)
    have h1 := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ x / 4) hexp1
    rw [Real.rpow_one] at h1
    change (x / 4) ^ (1 / (r' : ℝ)) ≤ x; linarith
  have h2y1_N : 2 * y1 ^ r' ≤ (N : ℝ) := by
    have hy1r : y1 ^ r' = x / 4 := by
      dsimp [y1]; rw [← Real.rpow_natCast, ← Real.rpow_mul hx4_pos.le,
        one_div_mul_cancel (by positivity : (r' : ℝ) ≠ 0), Real.rpow_one]
    rw [hy1r]; linarith [Nat.lt_floor_add_one x]
  have hS2_y1 : |(∑ p ∈ Pall.filter (fun p => p ≤ ⌊y1⌋₊) \ Wp, (1 : ℝ) / (p : ℝ)) - (1 - γ) * L2| ≤
      AcConst r C0 * Real.log L2 := by
    let Py1 := Pall.filter (fun p => p ≤ ⌊y1⌋₊)
    have hWp_sub_Py1 : Wp ⊆ Py1 := fun p hp => Finset.mem_filter.mpr ⟨hWp_sub_Pall hp, Nat.le_floor ((hWp p hp).2.2.2.2.trans hWle_y1)⟩
    have hsd : ∑ p ∈ Py1 \ Wp, (1 : ℝ) / (p : ℝ) = (∑ p ∈ Py1, (1 : ℝ) / (p : ℝ)) - (∑ p ∈ Wp, (1 : ℝ) / (p : ℝ)) := by
      have := Finset.sum_sdiff hWp_sub_Py1 (f := fun p : ℕ => (1 : ℝ) / (p : ℝ)); linarith
    change |(∑ p ∈ Py1 \ Wp, (1 : ℝ) / (p : ℝ)) - (1 - γ) * L2| ≤ AcConst r C0 * Real.log L2
    rw [hsd]
    have hloglogy1 : |Real.log (Real.log y1) - L2| ≤ Real.log ((r + 2 : ℕ) : ℝ) + 2 := by
      have hly1 : Real.log y1 = Real.log (x / 4) / (r' : ℝ) := by dsimp [y1]; rw [Real.log_rpow hx4_pos]; ring
      have hlogx4_hi : Real.log (x / 4) ≤ L := Real.log_le_log hx4_pos (by linarith)
      have hll_lo : L2 - Real.log 2 - Real.log (r' : ℝ) ≤ Real.log (Real.log y1) := by
        rw [hly1, Real.log_div (by linarith) (by positivity)]
        have h1 := Real.log_le_log (by linarith) hlogx4_lo
        rw [Real.log_div hL_pos.ne' (by norm_num)] at h1; dsimp [L2]; linarith
      have hll_hi : Real.log (Real.log y1) ≤ L2 := by
        rw [hly1, Real.log_div (by linarith) (by positivity)]
        have h1 : Real.log (Real.log (x / 4)) ≤ L2 := Real.log_le_log (by linarith) hlogx4_hi
        have h2 : 0 ≤ Real.log (r' : ℝ) := Real.log_nonneg (by exact_mod_cast hr'1); linarith
      have hlogr : Real.log (r' : ℝ) ≤ Real.log ((r + 2 : ℕ) : ℝ) := Real.log_le_log (by positivity) hrr
      have hlog2 : Real.log 2 ≤ 2 := by linarith [Real.log_two_lt_d9]
      rw [abs_le]; constructor <;> linarith
    have h1 := helper_Pall_Py_sum hb0 hx_e100 hbx y1 hy1_ge100 hy1_le_x
    rw [abs_le] at h1 hloglogy1 hWp_sum ⊢
    have hbd := helper_AcConst_sum_le (r := r) hC0 hlogL2_10
    constructor <;> linarith
  have hGlo := helper_G_lower_gen hk hσ0 hσ1 hC0 hx hb0 hbx hW hWp hWWp hvr hr'1 hkr' hγ0 hγ1 hWsum
    hy1_ge100 hWle_y1 hy1_le_x h2y1_N (by linarith) le_rfl hS2_y1
  have hpart : MrDef r b (Finset.range (N + 1)) =
      MrDef r b ((Finset.range (N + 1)).filter (fun d => inGDef k W Wp d)) +
      MrDef r b ((Finset.range (N + 1)).filter (fun d => ¬ inGDef k W Wp d)) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.range (N + 1)) (fun d => inGDef k W Wp d) _).symm
  dsimp [beta, main, err] at hGlo hMr_upper ⊢
  linarith

theorem main_mertens_sums :
    ∀ (r k : ℕ) (δ0 σ0 C0 : ℝ), 1 ≤ k → 0 < δ0 → δ0 ≤ 1/4 → 0 < σ0 → σ0 ≤ 1/5 → 1 ≤ C0 →
      ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        let L : ℝ := Real.log x
        let L2 : ℝ := Real.log L
        ∀ b : ℤ, b ≠ 0 → (Int.natAbs b : ℝ) ≤ x →
        ∀ W Wp : Finset ℕ,
          (∀ p ∈ W, Nat.Prime p ∧ Odd p ∧ ¬ ((p:ℤ) ∣ b) ∧ L^3 < (p:ℝ) ∧ (p:ℝ) ≤ Real.exp (L^(1/2:ℝ))) →
          (∀ p ∈ Wp, Nat.Prime p ∧ Odd p ∧ ¬ ((p:ℤ) ∣ b) ∧ L^3 < (p:ℝ) ∧ (p:ℝ) ≤ Real.exp (L^(1/2:ℝ))) →
          W ⊆ Wp →
          (∑ p ∈ Wp.filter (fun p => p ∉ W), 1 / (p:ℝ)) ≤ C0 * Real.log L2 →
          let rho : ℕ → ℝ := fun d => ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
          let rfun : ℕ → ℝ := fun d => if Nat.Coprime d (Int.natAbs b) ∧ Even (b * (d:ℤ)) then rho d else 0
          let Mr : Finset ℕ → ℝ := fun S => ∑ d ∈ S, if ArithmeticFunction.cardFactors d = r then rfun d / (d:ℝ) else 0
          let inG : ℕ → Prop := fun d => Squarefree d ∧ ((d.primeFactors.filter (fun p => p ∈ W)).card ≥ k) ∧ (∀ p ∈ d.primeFactors, ∀ p' ∈ d.primeFactors, p ∈ Wp → p' ∈ Wp → p < p' → 8 * Real.log (p:ℝ) ≤ Real.log (p':ℝ))
          let inU : ℕ → Prop := fun d => (d.primeFactors.filter (fun p => p ∈ Wp)).card ≥ k
          let varpi : ℕ := if Even b then 0 else 1
          let r' : ℕ := r - varpi
          varpi ≤ r →
          let main : ℝ := (1 / (2:ℝ)^varpi) * L2^r' / (Nat.factorial r' : ℝ)
          let err : ℝ := if r' = 0 then 0 else K * L2^(r'-1) * Real.log L2
          ∀ γ : ℝ, 0 ≤ γ → γ ≤ 1/2 → |∑ p ∈ W, 1 / (p:ℝ) - γ * L2| ≤ C0 * Real.log L2 →
            let beta : ℝ := ∑ i ∈ Finset.Icc k r', (Nat.choose r' i : ℝ) * γ^i * (1-γ)^(r'-i)
            |Mr (Finset.range (Nat.floor x + 1)) - main| ≤ err ∧
            (beta - (r:ℝ) * δ0) * main - err ≤ Mr ((Finset.range (Nat.floor (Real.exp (L^(1-δ0))) + 1)).filter (fun d => inG d)) ∧
            Mr ((Finset.range (Nat.floor x + 1)).filter (fun d => inU d)) ≤ beta * main + err ∧
            Mr ((Finset.range (Nat.floor x + 1)).filter (fun d => ¬ inG d)) ≤ (1 - beta) * main + err ∧
            Mr ((Finset.range (Nat.floor x + 1)).filter (fun d => x^σ0 < (d:ℝ))) ≤ (if r' = 0 then 0 else K * L2^(r'-1)) := by
  intro r k δ0 σ0 C0 hk hδ0 hδ1 hσ0 hσ1 hC0
  refine ⟨KConst r σ0 C0, KConst_pos r hσ0 hσ1 hC0, X0Const r σ0 C0, ?_⟩
  intro x hx L L2 b hb0 hbx W Wp hW hWp hWWp hWpDiff rho rfun Mr inG inU varpi r' hvr main err γ hγ0 hγ1 hWsum beta
  obtain ⟨_, _, hx_1000, hx_sig, _, _, _, _, _, _, hL2_pos, _, hlogL2_pos, _, _, _, _⟩ :=
    scale_facts (r := r) hσ0 hσ1 hC0 hx
  have hMr_eq : ∀ s, Mr s = MrDef r b s := fun _ => rfl
  have hfG : ∀ M, (Finset.range (M + 1)).filter (fun d => inG d) =
      (Finset.range (M + 1)).filter (fun d => inGDef k W Wp d) := fun M => by
    ext d; simp [Finset.mem_filter, inG, inGDef]
  have hfnotG : (Finset.range (⌊x⌋₊ + 1)).filter (fun d => ¬ inG d) =
      (Finset.range (⌊x⌋₊ + 1)).filter (fun d => ¬ inGDef k W Wp d) := by
    ext d; simp [Finset.mem_filter, inG, inGDef]
  have hfU : (Finset.range (⌊x⌋₊ + 1)).filter (fun d => inU d) =
      (Finset.range (⌊x⌋₊ + 1)).filter (fun d => inUDef k Wp d) := by
    ext d; simp [Finset.mem_filter, inU, inUDef]
  have hmain_eq : main = (1 / (2 : ℝ) ^ varpiDef b) * (Real.log (Real.log x)) ^ (r - varpiDef b) /
      ((r - varpiDef b).factorial : ℝ) := rfl
  have hbeta_eq : beta = ∑ i ∈ Finset.Icc k (r - varpiDef b),
      (Nat.choose (r - varpiDef b) i : ℝ) * γ ^ i * (1 - γ) ^ (r - varpiDef b - i) := by
    dsimp [beta, r', varpi, varpiDef]
  by_cases hr'0 : r' = 0
  · have h0 := case_r'_zero (r := r) (k := k) (δ0 := δ0) (σ0 := σ0) (x := x) (γ := γ) (b := b) (W := W) (Wp := Wp)
      hk hδ0 hx_1000 hx_sig hWp hWWp hvr hr'0
    dsimp only at h0
    have herr0 : err = 0 := by dsimp [err]; rw [ite_eq_left hr'0]
    rw [herr0, ite_eq_left hr'0, hMr_eq, hMr_eq, hMr_eq, hMr_eq, hMr_eq, hfG, hfU, hfnotG, hmain_eq, hbeta_eq]
    refine ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, ?_⟩
    convert h0.2.2.2.2 using 2
  · have hr'1 : 1 ≤ r' := by omega
    have herr_eq : err = KConst r σ0 C0 * (Real.log (Real.log x)) ^ (r - varpiDef b - 1) *
        Real.log (Real.log (Real.log x)) := by
      dsimp [err]; rw [ite_eq_right hr'0]; dsimp [L2, L, r', varpi, varpiDef]
    have hI5 := helper_ineq5 hσ0 hσ1 hC0 hx hb0 hbx hvr hr'1
    have hMu := helper_ineq1_upper hσ0 hσ1 hC0 hx hb0 hbx hvr hr'1
    have hMl := helper_ineq1_lower hσ0 hσ1 hC0 hx hb0 hbx hvr hr'1
    dsimp only at hI5 hMu hMl
    have herr_nn : 0 ≤ err := by rw [herr_eq]; have := KConst_pos r hσ0 hσ1 hC0; positivity
    have hI1 : |Mr (Finset.range (⌊x⌋₊ + 1)) - main| ≤ err := by
      rw [hMr_eq, hmain_eq, abs_le]; constructor <;> linarith [hMu, hMl, herr_eq]
    by_cases hkr' : r' < k
    · have hbeta0 : beta = 0 := by dsimp [beta]; rw [Finset.Icc_eq_empty (by omega)]; simp
      have hU_empty : MrDef r b ((Finset.range (⌊x⌋₊ + 1)).filter (fun d => inUDef k Wp d)) = 0 := by
        refine Finset.sum_eq_zero fun d hd => ?_
        split_ifs with hcf
        · by_cases hrf : rfunDef b d = 0
          · simp [hrf]
          · exfalso
            unfold rfunDef at hrf
            have hcond : Nat.Coprime d b.natAbs ∧ Even (b * (d : ℤ)) := by
              by_contra hc; rw [ite_eq_right hc] at hrf; exact hrf rfl
            have hinU : (d.primeFactors.filter (fun p => p ∈ Wp)).card ≥ k := (Finset.mem_filter.mp hd).2
            have hle_r' : (d.primeFactors.filter (fun p => p ∈ Wp)).card ≤ r' := by
              by_cases hbe : Even b
              · have hv0 : varpi = 0 := by dsimp [varpi]; rw [ite_eq_left hbe]
                have h1 := (Finset.card_filter_le d.primeFactors (fun p => p ∈ Wp)).trans (card_primeFactors_le_cardFactors d)
                omega
              · have hv1 : varpi = 1 := by dsimp [varpi]; rw [ite_eq_right hbe]
                have hd0 : d ≠ 0 := fun h => by subst h; simp at hcf; omega
                have h2d : 2 ∣ d := by
                  obtain ⟨t, ht⟩ := hcond.2
                  have h2bd : (2 : ℤ) ∣ b * (d : ℤ) := ⟨t, by omega⟩
                  have h2b : ¬ (2 : ℤ) ∣ b := fun ⟨u, hu⟩ => hbe ⟨u, by omega⟩
                  exact Int.ofNat_dvd.mp ((Int.prime_two.dvd_or_dvd h2bd).resolve_left h2b)
                have h2mem : 2 ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2d, hd0⟩
                have h2not : 2 ∉ Wp := fun h => Nat.not_odd_iff_even.mpr even_two (hWp 2 h).2.1
                have hsub : d.primeFactors.filter (fun p => p ∈ Wp) ⊆ d.primeFactors.erase 2 := fun p hp =>
                  Finset.mem_erase.mpr ⟨fun h => h2not (h ▸ (Finset.mem_filter.mp hp).2), (Finset.mem_filter.mp hp).1⟩
                have h1 := Finset.card_le_card hsub
                have hce := Finset.card_erase_of_mem h2mem
                have hcf_le := card_primeFactors_le_cardFactors d
                omega
            omega
        · rfl
      have hnotG_le : MrDef r b ((Finset.range (⌊x⌋₊ + 1)).filter (fun d => ¬ inGDef k W Wp d)) ≤
          MrDef r b (Finset.range (⌊x⌋₊ + 1)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun d _ _ => by
          split_ifs
          · exact div_nonneg (rfunDef_nonneg b d) (Nat.cast_nonneg d)
          · exact le_rfl
      have hmain_nn : 0 ≤ main := by dsimp [main]; positivity
      have hG_nn := MrDef_nonneg r b ((Finset.range (⌊Real.exp (L ^ (1 - δ0))⌋₊ + 1)).filter (fun d => inGDef k W Wp d))
      refine ⟨hI1, ?_, ?_, ?_, ?_⟩
      · rw [hMr_eq, hfG, hbeta0]
        have hrδ_nn : 0 ≤ (r : ℝ) * δ0 * main := mul_nonneg (mul_nonneg (Nat.cast_nonneg r) hδ0.le) hmain_nn
        linarith
      · rw [hMr_eq, hfU, hU_empty, hbeta0]; linarith
      · rw [hMr_eq, hfnotG, hbeta0]; rw [hMr_eq] at hI1; linarith [(abs_le.mp hI1).2]
      · rw [hMr_eq, ite_eq_right hr'0]; convert hI5 using 1; congr 1
    · push Not at hkr'
      have hI3 := helper_ineq3 hk hσ0 hσ1 hC0 hx hb0 hbx hWp hWWp hWpDiff hvr hr'1 hkr' hγ0 hγ1 hWsum
      have hI2 := helper_ineq2 hk hδ0 hδ1 hσ0 hσ1 hC0 hx hb0 hbx hW hWp hWWp hWpDiff hvr hr'1 hkr' hγ0 hγ1 hWsum
      have hI4 := helper_ineq4 hk hσ0 hσ1 hC0 hx hb0 hbx hW hWp hWWp hWpDiff hvr hr'1 hkr' hγ0 hγ1 hWsum hMu
      dsimp only at hI2 hI3 hI4
      refine ⟨hI1, ?_, ?_, ?_, ?_⟩
      · rw [hMr_eq, hfG, hmain_eq, hbeta_eq, herr_eq]; exact hI2
      · rw [hMr_eq, hfU, hmain_eq, hbeta_eq, herr_eq]; exact hI3
      · rw [hMr_eq, hfnotG, hmain_eq, hbeta_eq, herr_eq]; exact hI4
      · rw [hMr_eq, ite_eq_right hr'0]; convert hI5 using 1; congr 1

end
end KcOMS

theorem Conjectures.Goldbach.KcOmegaMertensSums : (by
  classical
  exact
    ∀ (r k : ℕ) (δ0 σ0 C0 : ℝ), 1 ≤ k → 0 < δ0 → δ0 ≤ 1/4 → 0 < σ0 → σ0 ≤ 1/5 → 1 ≤ C0 →
      ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        let L : ℝ := Real.log x
        let L2 : ℝ := Real.log L
        ∀ b : ℤ, b ≠ 0 → (Int.natAbs b : ℝ) ≤ x →
        ∀ W Wp : Finset ℕ,
          (∀ p ∈ W, Nat.Prime p ∧ Odd p ∧ ¬ ((p:ℤ) ∣ b) ∧ L^3 < (p:ℝ) ∧ (p:ℝ) ≤ Real.exp (L^(1/2:ℝ))) →
          (∀ p ∈ Wp, Nat.Prime p ∧ Odd p ∧ ¬ ((p:ℤ) ∣ b) ∧ L^3 < (p:ℝ) ∧ (p:ℝ) ≤ Real.exp (L^(1/2:ℝ))) →
          W ⊆ Wp →
          (∑ p ∈ Wp.filter (fun p => p ∉ W), 1 / (p:ℝ)) ≤ C0 * Real.log L2 →
          let rho : ℕ → ℝ := fun d => ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
          let rfun : ℕ → ℝ := fun d => if Nat.Coprime d (Int.natAbs b) ∧ Even (b * (d:ℤ)) then rho d else 0
          let Mr : Finset ℕ → ℝ := fun S => ∑ d ∈ S, if ArithmeticFunction.cardFactors d = r then rfun d / (d:ℝ) else 0
          let inG : ℕ → Prop := fun d => Squarefree d ∧ ((d.primeFactors.filter (fun p => p ∈ W)).card ≥ k) ∧ (∀ p ∈ d.primeFactors, ∀ p' ∈ d.primeFactors, p ∈ Wp → p' ∈ Wp → p < p' → 8 * Real.log (p:ℝ) ≤ Real.log (p':ℝ))
          let inU : ℕ → Prop := fun d => (d.primeFactors.filter (fun p => p ∈ Wp)).card ≥ k
          let varpi : ℕ := if Even b then 0 else 1
          let r' : ℕ := r - varpi
          varpi ≤ r →
          let main : ℝ := (1 / (2:ℝ)^varpi) * L2^r' / (Nat.factorial r' : ℝ)
          let err : ℝ := if r' = 0 then 0 else K * L2^(r'-1) * Real.log L2
          ∀ γ : ℝ, 0 ≤ γ → γ ≤ 1/2 → |∑ p ∈ W, 1 / (p:ℝ) - γ * L2| ≤ C0 * Real.log L2 →
            let beta : ℝ := ∑ i ∈ Finset.Icc k r', (Nat.choose r' i : ℝ) * γ^i * (1-γ)^(r'-i)
            |Mr (Finset.range (Nat.floor x + 1)) - main| ≤ err ∧
            (beta - (r:ℝ) * δ0) * main - err ≤ Mr ((Finset.range (Nat.floor (Real.exp (L^(1-δ0))) + 1)).filter (fun d => inG d)) ∧
            Mr ((Finset.range (Nat.floor x + 1)).filter (fun d => inU d)) ≤ beta * main + err ∧
            Mr ((Finset.range (Nat.floor x + 1)).filter (fun d => ¬ inG d)) ≤ (1 - beta) * main + err ∧
            Mr ((Finset.range (Nat.floor x + 1)).filter (fun d => x^σ0 < (d:ℝ))) ≤ (if r' = 0 then 0 else K * L2^(r'-1))) :=
  KcOMS.main_mertens_sums
