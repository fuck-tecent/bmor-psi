import Mathlib
import Main
import Conjectures.Goldbach.GmUnsmoothPsiAp
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.SlabData
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Parameters
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.FourPoleEven

noncomputable section
namespace Even4AP.AnalyticTail

open Real Complex Finset Filter Metric Set MeasureTheory ArithmeticFunction
open scoped BigOperators Topology Classical
open Conjectures.Goldbach.GmUnsmoothPsiApAux PrimePowerAP.FourPole Even4AP Even4AP.FourPoleEven

private lemma log_pow_div_sqrt_antitone4 {k : ℕ} (hk : 1 ≤ k) {a b : ℝ}
    (ha : 0 < a) (hloga : 2 * (k : ℝ) ≤ Real.log a) (hab : a ≤ b) :
    (Real.log b) ^ k / Real.sqrt b ≤ (Real.log a) ^ k / Real.sqrt a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hrewrite : ∀ {x : ℝ}, 0 < x →
      (Real.log x) ^ k / Real.sqrt x = (Real.log x) ^ k * Real.exp (-(Real.log x) / 2) := by
    intro x hx
    have hsq : Real.sqrt x = Real.exp (Real.log x / 2) := by
      refine (Real.sqrt_eq_iff_mul_self_eq hx.le (Real.exp_pos _).le).mpr ?_
      rw [← Real.exp_add]
      have hhalf : Real.log x / 2 + Real.log x / 2 = Real.log x := by ring
      rw [hhalf, Real.exp_log hx]
    rw [hsq, div_eq_mul_inv, ← Real.exp_neg]
    congr 2; ring
  rw [hrewrite ha, hrewrite hb]
  let f : ℝ → ℝ := fun u => u ^ k * Real.exp (-u / 2)
  have hderiv : ∀ u : ℝ,
      HasDerivAt f (((k : ℝ) - u / 2) * u ^ (k - 1) * Real.exp (-u / 2)) u := by
    intro u
    have h1 : HasDerivAt (fun t : ℝ => t ^ k) ((k : ℝ) * u ^ (k - 1)) u := hasDerivAt_pow k u
    have h2 : HasDerivAt (fun t : ℝ => -t / 2) (-1 / 2 : ℝ) u := by
      simpa using ((hasDerivAt_id u).neg.div_const (2 : ℝ))
    have h4 := h1.mul h2.exp
    convert h4 using 1
    cases k with
    | zero => omega
    | succ m => simp only [Nat.succ_sub_one, pow_succ]; ring
  have hanti : AntitoneOn f (Set.Ici (2 * (k : ℝ))) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _)
      (Differentiable.continuous fun u => (hderiv u).differentiableAt).continuousOn
      (fun u _ => (hderiv u).differentiableAt.differentiableWithinAt) fun u hu => ?_
    rw [interior_Ici, Set.mem_Ioi] at hu
    have hu0 : 0 ≤ u := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith only [hu, hk0]
    rw [(hderiv u).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hu]) (pow_nonneg hu0 _)) (Real.exp_pos _).le
  have hlog_le : Real.log a ≤ Real.log b := Real.log_le_log ha hab
  exact hanti hloga (hloga.trans hlog_le) hlog_le

private lemma log_div_rpow_antitone4 {α : ℝ} (hα : 0 < α) {a b : ℝ}
    (ha : 0 < a) (hloga : 1 ≤ α * Real.log a) (hab : a ≤ b) :
    Real.log b / b ^ α ≤ Real.log a / a ^ α := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hrw : ∀ {x : ℝ}, 0 < x → Real.log x / x ^ α = Real.log x * Real.exp (-α * Real.log x) := by
    intro x hx
    rw [Real.rpow_def_of_pos hx, div_eq_mul_inv, ← Real.exp_neg]
    congr 2; ring
  rw [hrw ha, hrw hb]
  let f : ℝ → ℝ := fun u => u * Real.exp (-α * u)
  have hderiv : ∀ u : ℝ, HasDerivAt f ((1 - α * u) * Real.exp (-α * u)) u := by
    intro u
    have h1 := (hasDerivAt_id u).mul ((((hasDerivAt_id u).const_mul (-α)).exp))
    change HasDerivAt f _ u
    exact h1.congr_deriv (by simp only [id_eq]; ring)
  have hanti : AntitoneOn f (Set.Ici (1 / α)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _)
      (Differentiable.continuous fun u => (hderiv u).differentiableAt).continuousOn
      (fun u _ => (hderiv u).differentiableAt.differentiableWithinAt) fun u hu => ?_
    rw [interior_Ici, Set.mem_Ioi] at hu
    have h1 : 1 ≤ α * u := by
      have := mul_lt_mul_of_pos_left hu hα
      rw [mul_one_div_cancel hα.ne'] at this
      exact this.le
    rw [(hderiv u).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [h1]) (Real.exp_pos _).le
  have hlo : 1 / α ≤ Real.log a := (div_le_iff₀ hα).mpr (by linarith only [hloga])
  exact hanti hlo (hlo.trans (Real.log_le_log ha hab)) (Real.log_le_log ha hab)

private lemma log_pow_div_sqrt_antitone {k : ℕ} (hk : 1 ≤ k) {a b : ℝ}
    (ha : 0 < a) (hloga : 2 * (k : ℝ) ≤ Real.log a) (hab : a ≤ b) :
    (Real.log b) ^ k / Real.sqrt b ≤ (Real.log a) ^ k / Real.sqrt a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hrewrite : ∀ {x : ℝ}, 0 < x →
      (Real.log x) ^ k / Real.sqrt x = (Real.log x) ^ k * Real.exp (-(Real.log x) / 2) := by
    intro x hx
    have hsq : Real.sqrt x = Real.exp (Real.log x / 2) := by
      refine (Real.sqrt_eq_iff_mul_self_eq hx.le (Real.exp_pos _).le).mpr ?_
      rw [← Real.exp_add]
      have hhalf : Real.log x / 2 + Real.log x / 2 = Real.log x := by ring
      rw [hhalf, Real.exp_log hx]
    rw [hsq, div_eq_mul_inv, ← Real.exp_neg]
    congr 2; ring
  rw [hrewrite ha, hrewrite hb]
  let f : ℝ → ℝ := fun u => u ^ k * Real.exp (-u / 2)
  have hderiv : ∀ u : ℝ,
      HasDerivAt f (((k : ℝ) - u / 2) * u ^ (k - 1) * Real.exp (-u / 2)) u := by
    intro u
    have h1 : HasDerivAt (fun t : ℝ => t ^ k) ((k : ℝ) * u ^ (k - 1)) u := hasDerivAt_pow k u
    have h2 : HasDerivAt (fun t : ℝ => -t / 2) (-1 / 2 : ℝ) u := by
      simpa using ((hasDerivAt_id u).neg.div_const (2 : ℝ))
    have h4 := h1.mul h2.exp
    convert h4 using 1
    cases k with
    | zero => omega
    | succ m => simp only [Nat.succ_sub_one, pow_succ]; ring
  have hanti : AntitoneOn f (Set.Ici (2 * (k : ℝ))) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _)
      (Differentiable.continuous fun u => (hderiv u).differentiableAt).continuousOn
      (fun u _ => (hderiv u).differentiableAt.differentiableWithinAt) fun u hu => ?_
    rw [interior_Ici, Set.mem_Ioi] at hu
    have hu0 : 0 ≤ u := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith only [hu, hk0]
    rw [(hderiv u).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hu]) (pow_nonneg hu0 _)) (Real.exp_pos _).le
  have hlog_le : Real.log a ≤ Real.log b := Real.log_le_log ha hab
  exact hanti hloga (hloga.trans hlog_le) hlog_le



private lemma log_div_rpow_antitone {α a b : ℝ} (hα : 0 < α) (ha : 0 < a)
    (hloga : 1 / α ≤ Real.log a) (hab : a ≤ b) :
    Real.log b / b ^ α ≤ Real.log a / a ^ α := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hrewrite : ∀ {x : ℝ}, 0 < x → Real.log x / x ^ α = Real.log x * Real.exp (-α * Real.log x) := by
    intro x hx
    have hpow : x ^ α = Real.exp (α * Real.log x) := by rw [Real.rpow_def_of_pos hx, mul_comm]
    rw [hpow, div_eq_mul_inv, ← Real.exp_neg, show -(α * Real.log x) = -α * Real.log x by ring]
  rw [hrewrite ha, hrewrite hb]
  let f : ℝ → ℝ := fun u => u * Real.exp (-α * u)
  have hderiv : ∀ u : ℝ, HasDerivAt f ((1 - α * u) * Real.exp (-α * u)) u := by
    intro u
    have h1 : HasDerivAt (fun t : ℝ => t) 1 u := hasDerivAt_id u
    have h2 : HasDerivAt (fun t : ℝ => -α * t) (-α) u := by simpa using (hasDerivAt_id u).const_mul (-α)
    have h4 := h1.mul h2.exp
    convert h4 using 1; ring
  have hanti : AntitoneOn f (Set.Ici (1 / α)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _)
      (Differentiable.continuous fun u => (hderiv u).differentiableAt).continuousOn
      (fun u _ => (hderiv u).differentiableAt.differentiableWithinAt) fun u hu => ?_
    rw [interior_Ici, Set.mem_Ioi] at hu
    have h1 : 1 ≤ α * u := by
      have := mul_le_mul_of_nonneg_left hu.le hα.le
      rw [mul_one_div_cancel hα.ne'] at this; exact this
    rw [(hderiv u).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
  have hlog_le : Real.log a ≤ Real.log b := Real.log_le_log ha hab
  exact hanti hloga (hloga.trans hlog_le) hlog_le

private lemma riemannZeta_ne_zero_of_grh (hGRH : GRHHyp) :
    ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  intro s hs hne
  have hL : (1 : DirichletCharacter ℂ 1).LFunction = riemannZeta :=
    DirichletCharacter.LFunction_modOne_eq
  rw [← hL]
  exact hGRH 1 (1 : DirichletCharacter ℂ 1) s hs (Or.inr hne)

theorem psi_sub_theta_rh {x : ℝ} (hGRH : GRHHyp) (hx : (10 ^ 12 : ℝ) ≤ x) :
    0 ≤ Chebyshev.psi x - Chebyshev.theta x ∧
    Chebyshev.psi x - Chebyshev.theta x ≤
      1.008 * Real.sqrt x + 1.04 * x ^ (1 / 3 : ℝ) +
        1.4 * x ^ (1 / 4 : ℝ) + 2 * x ^ (1 / 5 : ℝ) * Real.log x := by
  have hx0 : 0 < x := by linarith
  have hx2 : 2 ≤ x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  set N : ℕ := ⌊Real.log x / Real.log 2⌋₊
  have hdiff : Chebyshev.psi x - Chebyshev.theta x =
      ∑ n ∈ Finset.Icc 2 N, Chebyshev.theta (x ^ ((1 : ℝ) / n)) := by
    rw [Chebyshev.psi_eq_theta_add_sum_theta hx2]; ring
  have hIcc_eq : Finset.Icc 1 ⌊Real.sqrt x⌋₊ = Finset.Ioc 0 ⌊Real.sqrt x⌋₊ := by
    ext k; simp [Nat.succ_le_iff]
  have hIcc_eq3 : Finset.Icc 1 ⌊x ^ (1 / 3 : ℝ)⌋₊ = Finset.Ioc 0 ⌊x ^ (1 / 3 : ℝ)⌋₊ := by
    ext k; simp [Nat.succ_le_iff]
  have hrh := Conjectures.Goldbach.RhSchoenfeldPsi (riemannZeta_ne_zero_of_grh hGRH)
  have hsx_ge : (10 ^ 6 : ℝ) ≤ Real.sqrt x :=
    Real.le_sqrt_of_sq_le (by norm_num at hx ⊢; linarith)
  have hsq_bnd : Chebyshev.theta (x ^ ((1 : ℝ) / 2)) ≤ 1.008 * Real.sqrt x := by
    rw [← Real.sqrt_eq_rpow]
    have htp := Chebyshev.theta_le_psi (Real.sqrt x)
    have hpsi := hrh (Real.sqrt x) (by linarith only [hsx_ge])
    rw [hIcc_eq] at hpsi
    have hpsi' : Chebyshev.psi (Real.sqrt x) - Real.sqrt x ≤
        Real.sqrt (Real.sqrt x) * (Real.log (Real.sqrt x)) ^ 2 / (8 * Real.pi) :=
      (abs_le.mp hpsi).2
    have hlog10_6 : 4 ≤ Real.log (10 ^ 6 : ℝ) := by
      have ha := (logLo_le_log_le_logHi (n := 1000000) (by norm_num)).1
      have hd : 13815000 ≤ logLo 1000000 := by decide +kernel
      have hdR : (13.815 : ℝ) ≤ (logLo 1000000 : ℝ) / 1000000 := by
        have h' : (13815000 : ℝ) ≤ (logLo 1000000 : ℝ) := by exact_mod_cast hd
        linarith only [h']
      push_cast at ha
      rw [show (10 ^ 6 : ℝ) = 1000000 by norm_num]
      linarith only [ha, hdR]
    have hanti := log_pow_div_sqrt_antitone (k := 2) (by norm_num) (by norm_num : (0 : ℝ) < 10 ^ 6)
      (by norm_num; simpa [show (1000000 : ℝ) = 10 ^ 6 by norm_num] using hlog10_6) hsx_ge
    have hlog10_hi : Real.log (10 ^ 6 : ℝ) ≤ 13.816 := by
      have ha := (logLo_le_log_le_logHi (n := 1000000) (by norm_num)).2
      have hd : logHi 1000000 ≤ 13816000 := by decide +kernel
      have hdR : (logHi 1000000 : ℝ) / 1000000 ≤ 13.816 := by
        have h' : (logHi 1000000 : ℝ) ≤ 13816000 := by exact_mod_cast hd
        linarith only [h']
      push_cast at ha
      rw [show (10 ^ 6 : ℝ) = 1000000 by norm_num]
      linarith only [ha, hdR]
    have hlog10_nn : 0 ≤ Real.log (10 ^ 6 : ℝ) := by linarith
    have hsq10 : Real.sqrt (10 ^ 6 : ℝ) = 10 ^ 3 := by
      rw [show (10 ^ 6 : ℝ) = (10 ^ 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hnum : (Real.log (Real.sqrt x)) ^ 2 / Real.sqrt (Real.sqrt x) ≤ 0.191 := by
      calc (Real.log (Real.sqrt x)) ^ 2 / Real.sqrt (Real.sqrt x)
          ≤ (Real.log (10 ^ 6 : ℝ)) ^ 2 / Real.sqrt (10 ^ 6 : ℝ) := hanti
        _ ≤ 13.816 ^ 2 / 10 ^ 3 := by rw [hsq10]; gcongr
        _ ≤ 0.191 := by norm_num
    have hpi : (3.1415 : ℝ) ≤ Real.pi := Real.pi_gt_d4.le
    have h0 : 0 < Real.sqrt (Real.sqrt x) := Real.sqrt_pos.mpr (by linarith only [hsx_ge])
    have hdiv : Real.sqrt (Real.sqrt x) * (Real.log (Real.sqrt x)) ^ 2 / (8 * Real.pi) ≤ 0.008 * Real.sqrt x := by
      have hssx : Real.sqrt (Real.sqrt x) * Real.sqrt (Real.sqrt x) = Real.sqrt x :=
        Real.mul_self_sqrt (Real.sqrt_nonneg x)
      have hratio : ((Real.log (Real.sqrt x)) ^ 2 / Real.sqrt (Real.sqrt x)) / (8 * Real.pi) ≤ 0.008 := by
        calc ((Real.log (Real.sqrt x)) ^ 2 / Real.sqrt (Real.sqrt x)) / (8 * Real.pi)
            ≤ 0.191 / (8 * 3.1415) := div_le_div₀ (by norm_num) hnum (by norm_num) (by linarith)
          _ ≤ 0.008 := by norm_num
      calc Real.sqrt (Real.sqrt x) * (Real.log (Real.sqrt x)) ^ 2 / (8 * Real.pi)
          = (Real.sqrt (Real.sqrt x) * Real.sqrt (Real.sqrt x)) *
              (((Real.log (Real.sqrt x)) ^ 2 / Real.sqrt (Real.sqrt x)) / (8 * Real.pi)) := by
            field_simp [h0.ne', Real.pi_ne_zero]
        _ = Real.sqrt x * (((Real.log (Real.sqrt x)) ^ 2 / Real.sqrt (Real.sqrt x)) / (8 * Real.pi)) := by rw [hssx]
        _ ≤ Real.sqrt x * 0.008 := mul_le_mul_of_nonneg_left hratio (Real.sqrt_nonneg x)
        _ = 0.008 * Real.sqrt x := by ring
    linarith only [htp, hpsi', hdiv]
  have hx13_ge : (10 ^ 4 : ℝ) ≤ x ^ (1 / 3 : ℝ) := by
    have h1 : (10 ^ 4 : ℝ) = ((10 ^ 12 : ℝ)) ^ (1 / 3 : ℝ) := by
      rw [show (10 ^ 12 : ℝ) = (10 ^ 4 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h1]
    exact Real.rpow_le_rpow (by positivity) hx (by norm_num)
  have hcb_bnd : Chebyshev.theta (x ^ ((1 : ℝ) / 3)) ≤ 1.04 * x ^ (1 / 3 : ℝ) := by
    have htp := Chebyshev.theta_le_psi (x ^ (1 / 3 : ℝ))
    have hpsi := hrh (x ^ (1 / 3 : ℝ)) (by linarith only [hx13_ge])
    rw [hIcc_eq3] at hpsi
    have hpsi' : Chebyshev.psi (x ^ (1 / 3 : ℝ)) - x ^ (1 / 3 : ℝ) ≤
        Real.sqrt (x ^ (1 / 3 : ℝ)) * (Real.log (x ^ (1 / 3 : ℝ))) ^ 2 / (8 * Real.pi) :=
      (abs_le.mp hpsi).2
    have hlog10_4 : 4 ≤ Real.log (10 ^ 4 : ℝ) := by
      have ha := (logLo_le_log_le_logHi (n := 10000) (by norm_num)).1
      have hd : 9210000 ≤ logLo 10000 := by decide +kernel
      have hdR : (9.21 : ℝ) ≤ (logLo 10000 : ℝ) / 1000000 := by
        have h' : (9210000 : ℝ) ≤ (logLo 10000 : ℝ) := by exact_mod_cast hd
        linarith only [h']
      push_cast at ha
      rw [show (10 ^ 4 : ℝ) = 10000 by norm_num]
      linarith only [ha, hdR]
    have hanti := log_pow_div_sqrt_antitone (k := 2) (by norm_num) (by norm_num : (0 : ℝ) < 10 ^ 4)
      (by norm_num; simpa [show (10000 : ℝ) = 10 ^ 4 by norm_num] using hlog10_4) hx13_ge
    have hlog104_hi : Real.log (10 ^ 4 : ℝ) ≤ 9.211 := by
      have ha := (logLo_le_log_le_logHi (n := 10000) (by norm_num)).2
      have hd : logHi 10000 ≤ 9211000 := by decide +kernel
      have hdR : (logHi 10000 : ℝ) / 1000000 ≤ 9.211 := by
        have h' : (logHi 10000 : ℝ) ≤ 9211000 := by exact_mod_cast hd
        linarith only [h']
      push_cast at ha
      rw [show (10 ^ 4 : ℝ) = 10000 by norm_num]
      linarith only [ha, hdR]
    have hsq104 : Real.sqrt (10 ^ 4 : ℝ) = 10 ^ 2 := by
      rw [show (10 ^ 4 : ℝ) = (10 ^ 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hnum : (Real.log (x ^ (1 / 3 : ℝ))) ^ 2 / Real.sqrt (x ^ (1 / 3 : ℝ)) ≤ 0.85 := by
      calc (Real.log (x ^ (1 / 3 : ℝ))) ^ 2 / Real.sqrt (x ^ (1 / 3 : ℝ))
          ≤ (Real.log (10 ^ 4 : ℝ)) ^ 2 / Real.sqrt (10 ^ 4 : ℝ) := hanti
        _ ≤ 9.211 ^ 2 / 10 ^ 2 := by rw [hsq104]; gcongr
        _ ≤ 0.85 := by norm_num
    have hpi : (3.1415 : ℝ) ≤ Real.pi := Real.pi_gt_d4.le
    have h0 : 0 < Real.sqrt (x ^ (1 / 3 : ℝ)) := Real.sqrt_pos.mpr (by linarith only [hx13_ge])
    have hdiv : Real.sqrt (x ^ (1 / 3 : ℝ)) * (Real.log (x ^ (1 / 3 : ℝ))) ^ 2 / (8 * Real.pi) ≤
        0.04 * x ^ (1 / 3 : ℝ) := by
      have hss : Real.sqrt (x ^ (1 / 3 : ℝ)) * Real.sqrt (x ^ (1 / 3 : ℝ)) = x ^ (1 / 3 : ℝ) :=
        Real.mul_self_sqrt (by linarith only [hx13_ge])
      have hratio : ((Real.log (x ^ (1 / 3 : ℝ))) ^ 2 / Real.sqrt (x ^ (1 / 3 : ℝ))) / (8 * Real.pi) ≤ 0.04 := by
        calc ((Real.log (x ^ (1 / 3 : ℝ))) ^ 2 / Real.sqrt (x ^ (1 / 3 : ℝ))) / (8 * Real.pi)
            ≤ 0.85 / (8 * 3.1415) := div_le_div₀ (by norm_num) hnum (by norm_num) (by linarith)
          _ ≤ 0.04 := by norm_num
      calc Real.sqrt (x ^ (1 / 3 : ℝ)) * (Real.log (x ^ (1 / 3 : ℝ))) ^ 2 / (8 * Real.pi)
          = (Real.sqrt (x ^ (1 / 3 : ℝ)) * Real.sqrt (x ^ (1 / 3 : ℝ))) *
              (((Real.log (x ^ (1 / 3 : ℝ))) ^ 2 / Real.sqrt (x ^ (1 / 3 : ℝ))) / (8 * Real.pi)) := by
            field_simp [h0.ne', Real.pi_ne_zero]
        _ = x ^ (1 / 3 : ℝ) * (((Real.log (x ^ (1 / 3 : ℝ))) ^ 2 / Real.sqrt (x ^ (1 / 3 : ℝ))) / (8 * Real.pi)) := by rw [hss]
        _ ≤ x ^ (1 / 3 : ℝ) * 0.04 := mul_le_mul_of_nonneg_left hratio (by linarith only [hx13_ge])
        _ = 0.04 * x ^ (1 / 3 : ℝ) := by ring
    norm_num at htp hpsi' hdiv ⊢
    linarith only [htp, hpsi', hdiv]
  have hq4_bnd : Chebyshev.theta (x ^ ((1 : ℝ) / 4)) ≤ 1.4 * x ^ (1 / 4 : ℝ) := by
    have h1 := Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg hx0.le (1 / 4 : ℝ))
    have hl4 : Real.log 4 ≤ 1.4 := by
      have ha := (logLo_le_log_le_logHi (n := 4) (by norm_num)).2
      have hd : logHi 4 ≤ 1387000 := by decide +kernel
      have hdR : (logHi 4 : ℝ) / 1000000 ≤ 1.387 := by
        have h' : (logHi 4 : ℝ) ≤ 1387000 := by exact_mod_cast hd
        linarith only [h']
      norm_num at ha ⊢; linarith only [ha, hdR]
    have hp : 0 ≤ x ^ (1 / 4 : ℝ) := Real.rpow_nonneg hx0.le _
    nlinarith only [h1, hl4, hp]
  have hhigh5 : ∑ n ∈ Finset.Icc 5 N, Chebyshev.theta (x ^ ((1 : ℝ) / n)) ≤
      2 * x ^ (1 / 5 : ℝ) * Real.log x := by
    have hterm : ∀ n ∈ Finset.Icc 5 N, Chebyshev.theta (x ^ ((1 : ℝ) / n)) ≤ Real.log 4 * x ^ (1 / 5 : ℝ) := by
      intro n hn
      have hn5 : (5 : ℕ) ≤ n := (Finset.mem_Icc.mp hn).1
      have hn5r : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn5
      have hexp : (1 : ℝ) / (n : ℝ) ≤ 1 / 5 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      calc Chebyshev.theta (x ^ ((1 : ℝ) / n))
          ≤ Real.log 4 * x ^ ((1 : ℝ) / n) := Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg hx0.le _)
        _ ≤ Real.log 4 * x ^ (1 / 5 : ℝ) := by gcongr
    have hcard : ((Finset.Icc 5 N).card : ℝ) ≤ Real.log x / Real.log 2 := by
      rw [Nat.card_Icc]
      have hc : ((N + 1 - 5 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : N + 1 - 5 ≤ N)
      linarith [Nat.floor_le (div_nonneg hlog hlog2.le)]
    calc ∑ n ∈ Finset.Icc 5 N, Chebyshev.theta (x ^ ((1 : ℝ) / n))
        ≤ ∑ _n ∈ Finset.Icc 5 N, Real.log 4 * x ^ (1 / 5 : ℝ) := Finset.sum_le_sum hterm
      _ = ((Finset.Icc 5 N).card : ℝ) * (Real.log 4 * x ^ (1 / 5 : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Real.log x / Real.log 2) * (Real.log 4 * x ^ (1 / 5 : ℝ)) := by gcongr
      _ = 2 * x ^ (1 / 5 : ℝ) * Real.log x := by rw [hlog4]; field_simp
  have hN4 : 5 ≤ N := by
    have : (5 : ℝ) ≤ Real.log x / Real.log 2 := by
      have hlog10_12 : 20 ≤ Real.log x := by
        have ha := (logLo_le_log_le_logHi (n := 1000000) (by norm_num)).1
        have hd : 13815000 ≤ logLo 1000000 := by decide +kernel
        have hdR : (13.815 : ℝ) ≤ (logLo 1000000 : ℝ) / 1000000 := by
          have h' : (13815000 : ℝ) ≤ (logLo 1000000 : ℝ) := by exact_mod_cast hd
          linarith only [h']
        have h12 : Real.log (10 ^ 12 : ℝ) ≤ Real.log x := Real.log_le_log (by positivity) hx
        have hpow : Real.log (10 ^ 12 : ℝ) = 2 * Real.log (1000000 : ℝ) := by
          rw [show (10 ^ 12 : ℝ) = (1000000 : ℝ) ^ 2 by norm_num, Real.log_pow]; ring
        push_cast at ha
        linarith only [h12, hpow, ha, hdR]
      have hl2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
      rw [le_div_iff₀ hlog2]; linarith
    exact Nat.le_floor this
  have hsum_split : ∑ n ∈ Finset.Icc 2 N, Chebyshev.theta (x ^ ((1 : ℝ) / n)) =
      Chebyshev.theta (x ^ ((1 : ℝ) / 2)) + Chebyshev.theta (x ^ ((1 : ℝ) / 3)) +
      Chebyshev.theta (x ^ ((1 : ℝ) / 4)) + ∑ n ∈ Finset.Icc 5 N, Chebyshev.theta (x ^ ((1 : ℝ) / n)) := by
    let f : ℕ → ℝ := fun n => Chebyshev.theta (x ^ ((1 : ℝ) / n))
    have hstep : ∀ a : ℕ, a ≤ N → ∑ n ∈ Finset.Icc a N, f n = f a + ∑ n ∈ Finset.Icc (a + 1) N, f n := by
      intro a ha
      have heq : Finset.Icc a N = insert a (Finset.Icc (a + 1) N) := by
        ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      rw [heq, Finset.sum_insert (by simp)]
    have s1 := hstep 2 (by omega)
    have s2 := hstep 3 (by omega)
    have s3 := hstep 4 (by omega)
    dsimp only [f] at s1 s2 s3
    linarith only [s1, s2, s3]
  refine ⟨sub_nonneg.mpr (Chebyshev.theta_le_psi x), ?_⟩
  rw [hdiff, hsum_split]
  norm_num at hsq_bnd hcb_bnd hq4_bnd hhigh5 ⊢
  linarith only [hsq_bnd, hcb_bnd, hq4_bnd, hhigh5]

theorem psiAP_sub_thetaAP_bounds (hGRH : GRHHyp) {d a n : ℕ} (hn : 1000000000000 ≤ n) :
    let th := ∑ p ∈ (Finset.range (n + 1)).filter (fun p => p % d = a % d ∧ Nat.Prime p), Real.log (p : ℝ)
    0 ≤ psiAP (n : ℝ) d a - th ∧
    psiAP (n : ℝ) d a - th ≤
      1.008 * Real.sqrt (n : ℝ) + 1.04 * (n : ℝ) ^ (1 / 3 : ℝ) +
        1.4 * (n : ℝ) ^ (1 / 4 : ℝ) + 2 * (n : ℝ) ^ (1 / 5 : ℝ) * Real.log (n : ℝ) := by
  intro th
  unfold psiAP
  rw [Nat.floor_natCast]
  have hth_eq : th = ∑ p ∈ (Finset.Icc 1 n).filter (fun p => p % d = a % d),
      (if Nat.Prime p then Real.log (p : ℝ) else 0) := by
    dsimp [th]
    rw [Finset.sum_filter, Finset.sum_filter]
    have heq_set : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [heq_set, Finset.sum_insert (by simp)]
    simp only [Nat.not_prime_zero, and_false, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hm : k % d = a % d <;> by_cases hp : Nat.Prime k <;> simp [hm, hp]
  have hpsi_eq : ∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.ModEq d k a), ArithmeticFunction.vonMangoldt k =
      ∑ k ∈ (Finset.Icc 1 n).filter (fun k => k % d = a % d), ArithmeticFunction.vonMangoldt k := rfl
  rw [hpsi_eq, hth_eq, ← Finset.sum_sub_distrib]
  have hterm : ∀ k : ℕ, 0 ≤ ArithmeticFunction.vonMangoldt k - (if Nat.Prime k then Real.log (k : ℝ) else 0) := by
    intro k
    split_ifs with hp
    · rw [ArithmeticFunction.vonMangoldt_apply_prime hp, sub_self]
    · rw [sub_zero]; exact ArithmeticFunction.vonMangoldt_nonneg
  have hdiff_nn : 0 ≤ ∑ k ∈ (Finset.Icc 1 n).filter (fun k => k % d = a % d),
      (ArithmeticFunction.vonMangoldt k - if Nat.Prime k then Real.log (k : ℝ) else 0) :=
    Finset.sum_nonneg fun k _ => hterm k
  have hdiff_le : ∑ k ∈ (Finset.Icc 1 n).filter (fun k => k % d = a % d),
        (ArithmeticFunction.vonMangoldt k - if Nat.Prime k then Real.log (k : ℝ) else 0) ≤
      ∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.vonMangoldt k - if Nat.Prime k then Real.log (k : ℝ) else 0) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ => hterm k
  have hIcc : Finset.Icc 1 n = Finset.Ioc 0 n := by ext k; simp [Nat.succ_le_iff]
  have htot_eq : ∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.vonMangoldt k - if Nat.Prime k then Real.log (k : ℝ) else 0) =
      Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ) := by
    rw [Finset.sum_sub_distrib, Chebyshev.psi, Chebyshev.theta, Nat.floor_natCast, hIcc, Finset.sum_filter]
  have hrh := (psi_sub_theta_rh hGRH
    (show (10 ^ 12 : ℝ) ≤ (n : ℝ) from by exact_mod_cast (show 10 ^ 12 ≤ n by norm_num; omega))).2
  exact ⟨hdiff_nn, hdiff_le.trans (htot_eq ▸ hrh)⟩

theorem theta_of_psi_strong (hGRH : GRHHyp) {d a n : ℕ} (hn : 1000000000000 ≤ n)
    (hpsi : |psiAP (n : ℝ) d a - (n : ℝ) / (d.totient : ℝ)| ≤
      (n : ℝ) / ((3360 : ℝ) * Real.log (n : ℝ)) -
        ((Real.log 4 + 1.008) * Real.sqrt (n : ℝ) +
         1.04 * (n : ℝ) ^ (1 / 3 : ℝ) +
         1.4 * (n : ℝ) ^ (1 / 4 : ℝ) +
         2 * (n : ℝ) ^ (1 / 5 : ℝ) * Real.log (n : ℝ) +
         2 * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ))) :
    |∑ x11 ∈ Finset.range (n + 1) with x11 % d = a % d ∧ Nat.Prime x11, Real.log (x11 : ℝ) -
      (n : ℝ) / (d.totient : ℝ)| ≤
      (n : ℝ) / ((3360 : ℝ) * Real.log (n : ℝ)) -
        (Real.log 4 * Real.sqrt (n : ℝ) + 2 * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ)) := by
  have hb := psiAP_sub_thetaAP_bounds hGRH (d := d) (a := a) hn
  obtain ⟨hl, hr⟩ := abs_le.mp hpsi
  rw [abs_le]
  constructor <;> linarith only [hb.1, hb.2, hl, hr]


theorem tail_bound_of_grh (hGRH : GRHHyp) {d a n : ℕ}
    (hd3 : 3 ≤ d) (hd105 : d ≤ 105) (ha : Nat.Coprime a d) (hn : 110000000000000 ≤ n) :
    |psiAP (n : ℝ) d a - (n : ℝ) / (d.totient : ℝ)| ≤
      (n : ℝ) / ((3360 : ℝ) * Real.log (n : ℝ)) -
        ((Real.log 4 + 1.008) * Real.sqrt (n : ℝ) +
         1.04 * (n : ℝ) ^ (1 / 3 : ℝ) +
         1.4 * (n : ℝ) ^ (1 / 4 : ℝ) +
         2 * (n : ℝ) ^ (1 / 5 : ℝ) * Real.log (n : ℝ) +
         2 * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ)) := by
  set x : ℝ := (n : ℝ)
  set x0 : ℝ := (110000000000000 : ℝ)
  have hx0_le : x0 ≤ x := by dsimp [x0, x]; exact_mod_cast hn
  have hx0_pos : 0 < x0 := by positivity
  have hx_pos : 0 < x := lt_of_lt_of_le hx0_pos hx0_le
  have hx100 : (100 : ℝ) ≤ x := by linarith only [hx0_le]
  have hgm := Conjectures.Goldbach.GmUnsmoothPsiAp hGRH x d a hx100 hd3 ha
  have hlogx0_bounds := logLo_le_log_le_logHi (n := 110000000000000) (by norm_num)
  have hlogx0_lo : (32.331 : ℝ) ≤ Real.log x0 := by
    have h1 : 32331491 ≤ logLo 110000000000000 := by decide +kernel
    have h1R : (32331491 : ℝ) ≤ (logLo 110000000000000 : ℝ) := by exact_mod_cast h1
    have h2 : (logLo 110000000000000 : ℝ) / 1000000 ≤ Real.log x0 := by simpa [x0] using hlogx0_bounds.1
    linarith only [h1R, h2]
  have hlogx0_hi : Real.log x0 ≤ (32.332 : ℝ) := by
    have h1 : logHi 110000000000000 ≤ 32331542 := by decide +kernel
    have h1R : (logHi 110000000000000 : ℝ) ≤ 32331542 := by exact_mod_cast h1
    have h2 : Real.log x0 ≤ (logHi 110000000000000 : ℝ) / 1000000 := by simpa [x0] using hlogx0_bounds.2
    linarith only [h1R, h2]
  have hlogx_pos : 0 < Real.log x := by
    have := Real.log_le_log hx0_pos hx0_le
    linarith only [this, hlogx0_lo]
  have hlogd_hi : Real.log (d : ℝ) ≤ (4.654 : ℝ) := by
    have h1 : Real.log (d : ℝ) ≤ Real.log (105 : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < d)) (by exact_mod_cast hd105)
    have h2 := (logLo_le_log_le_logHi (n := 105) (by norm_num)).2
    have h3 : logHi 105 ≤ 4653969 := by decide +kernel
    have h3R : (logHi 105 : ℝ) ≤ 4653969 := by exact_mod_cast h3
    push_cast at h2; linarith only [h1, h2, h3R]
  have hsqx0 : (10488088 : ℝ) ≤ Real.sqrt x0 := Real.le_sqrt_of_sq_le (by norm_num [x0])
  have hanti1 : Real.log x / Real.sqrt x ≤ Real.log x0 / Real.sqrt x0 := by
    simpa only [pow_one] using
      log_pow_div_sqrt_antitone (k := 1) le_rfl hx0_pos (by push_cast; linarith only [hlogx0_lo]) hx0_le
  have hanti2 : (Real.log x) ^ 2 / Real.sqrt x ≤ (Real.log x0) ^ 2 / Real.sqrt x0 :=
    log_pow_div_sqrt_antitone (k := 2) (by norm_num) hx0_pos (by push_cast; linarith only [hlogx0_lo]) hx0_le
  have hanti3 : (Real.log x) ^ 3 / Real.sqrt x ≤ (Real.log x0) ^ 3 / Real.sqrt x0 :=
    log_pow_div_sqrt_antitone (k := 3) (by norm_num) hx0_pos (by push_cast; linarith only [hlogx0_lo]) hx0_le
  have hpi_lo : (3.1415 : ℝ) ≤ Real.pi := Real.pi_gt_d4.le
  have hq1 : Real.log x0 / Real.sqrt x0 ≤ 32.332 / 10488088 := by
    calc Real.log x0 / Real.sqrt x0 ≤ 32.332 / Real.sqrt x0 := by gcongr
      _ ≤ 32.332 / 10488088 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqx0
  have hq2 : (Real.log x0) ^ 2 / Real.sqrt x0 ≤ 32.332 ^ 2 / 10488088 := by
    have hsq_le : (Real.log x0) ^ 2 ≤ 32.332 ^ 2 := by nlinarith only [hlogx0_lo, hlogx0_hi]
    calc (Real.log x0) ^ 2 / Real.sqrt x0 ≤ 32.332 ^ 2 / Real.sqrt x0 := by gcongr
      _ ≤ 32.332 ^ 2 / 10488088 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqx0
  have hq3 : (Real.log x0) ^ 3 / Real.sqrt x0 ≤ 32.332 ^ 3 / 10488088 := by
    have hcb_le : (Real.log x0) ^ 3 ≤ 32.332 ^ 3 :=
      pow_le_pow_left₀ (by linarith only [hlogx0_lo]) hlogx0_hi 3
    calc (Real.log x0) ^ 3 / Real.sqrt x0 ≤ 32.332 ^ 3 / Real.sqrt x0 := by gcongr
      _ ≤ 32.332 ^ 3 / 10488088 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqx0
  have ht1 : (Real.log x) ^ 3 / Real.sqrt x / (8 * Real.pi) ≤ (32.332 ^ 3 / 10488088) / (8 * 3.1415) := by
    calc (Real.log x) ^ 3 / Real.sqrt x / (8 * Real.pi)
        ≤ (32.332 ^ 3 / 10488088) / (8 * Real.pi) :=
          div_le_div_of_nonneg_right (hanti3.trans hq3) (by positivity)
      _ ≤ (32.332 ^ 3 / 10488088) / (8 * 3.1415) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [hpi_lo])
  have ht2 : Real.log (d : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) / (2 * Real.pi) ≤
      4.654 * (32.332 ^ 2 / 10488088) / (2 * 3.1415) := by
    have hnum : Real.log (d : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) ≤ 4.654 * (32.332 ^ 2 / 10488088) :=
      mul_le_mul hlogd_hi (hanti2.trans hq2) (by positivity) (by norm_num)
    calc Real.log (d : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) / (2 * Real.pi)
        ≤ (4.654 * (32.332 ^ 2 / 10488088)) / (2 * Real.pi) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ (4.654 * (32.332 ^ 2 / 10488088)) / (2 * 3.1415) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [hpi_lo])
  have ht3 : (3 / 4 : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) ≤ (3 / 4 : ℝ) * (32.332 ^ 2 / 10488088) :=
    mul_le_mul_of_nonneg_left (hanti2.trans hq2) (by norm_num)
  have ht4 : (1 / 2 : ℝ) * Real.log (d : ℝ) * (Real.log x / Real.sqrt x) ≤
      (1 / 2 : ℝ) * 4.654 * (32.332 / 10488088) := by
    have h1 : (1 / 2 : ℝ) * Real.log (d : ℝ) ≤ (1 / 2 : ℝ) * 4.654 := by linarith only [hlogd_hi]
    exact mul_le_mul h1 (hanti1.trans hq1) (by positivity) (by norm_num)
  -- Bound the theta subtraction term monotonically for x ≥ x0 = 1.1e14!
  have hs6_x0 : (155 : ℝ) ≤ x0 ^ (1 / 6 : ℝ) := by
    have hpow : (155 : ℝ) ^ (6 : ℝ) ≤ x0 := by norm_num [x0]
    calc (155 : ℝ) = ((155 : ℝ) ^ (6 : ℝ)) ^ (1 / 6 : ℝ) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ x0 ^ (1 / 6 : ℝ) := Real.rpow_le_rpow (by positivity) hpow (by norm_num)
  have hs6_x : (155 : ℝ) ≤ x ^ (1 / 6 : ℝ) := hs6_x0.trans (Real.rpow_le_rpow hx0_pos.le hx0_le (by norm_num))
  have hs4_x0 : (3000 : ℝ) ≤ x0 ^ (1 / 4 : ℝ) := by
    have hpow : (3000 : ℝ) ^ (4 : ℝ) ≤ x0 := by norm_num [x0]
    calc (3000 : ℝ) = ((3000 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ x0 ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hpow (by norm_num)
  have hs4_x : (3000 : ℝ) ≤ x ^ (1 / 4 : ℝ) := hs4_x0.trans (Real.rpow_le_rpow hx0_pos.le hx0_le (by norm_num))
  have hs10_x0 : (16000 : ℝ) ≤ x0 ^ (3 / 10 : ℝ) := by
    have hpow : (16000 : ℝ) ^ (10 : ℝ) ≤ x0 ^ (3 : ℝ) := by norm_num [x0]
    calc (16000 : ℝ) = ((16000 : ℝ) ^ (10 : ℝ)) ^ (1 / 10 : ℝ) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (x0 ^ (3 : ℝ)) ^ (1 / 10 : ℝ) := Real.rpow_le_rpow (by positivity) hpow (by norm_num)
      _ = x0 ^ (3 / 10 : ℝ) := by rw [← Real.rpow_mul hx0_pos.le]; norm_num
  have hanti_16 : Real.log x / x ^ (1 / 6 : ℝ) ≤ Real.log x0 / x0 ^ (1 / 6 : ℝ) :=
    log_div_rpow_antitone4 (by norm_num) hx0_pos (by linarith only [hlogx0_lo]) hx0_le
  have hanti_310 : Real.log x / x ^ (3 / 10 : ℝ) ≤ Real.log x0 / x0 ^ (3 / 10 : ℝ) :=
    log_div_rpow_antitone4 (by norm_num) hx0_pos (by linarith only [hlogx0_lo]) hx0_le
  have hl4_bnd : Real.log 4 + 1.008 ≤ 2.4 := by
    have ha := (logLo_le_log_le_logHi (n := 4) (by norm_num)).2
    have hd : logHi 4 ≤ 1387000 := by decide +kernel
    have hdR : (logHi 4 : ℝ) / 1000000 ≤ 1.387 := by
      have h' : (logHi 4 : ℝ) ≤ 1387000 := by exact_mod_cast hd
      linarith only [h']
    norm_num at ha ⊢; linarith only [ha, hdR]
  have hsqx0_hi : Real.sqrt x0 ≤ 10488089 := by
    rw [Real.sqrt_le_iff]; constructor <;> norm_num [x0]
  have hlog_div_sq : Real.log x / Real.sqrt x ≤ 32.332 / 10488088 := hanti1.trans hq1
  -- Combine theta subtraction ratio against Real.sqrt x / (3360 * Real.log x):
  -- Need 3360 * (Real.log x / Real.sqrt x) * (gm/sqrt + theta_sub/sqrt) ≤ 1!
  have hth_sub_bnd :
      ((Real.log 4 + 1.008) * Real.sqrt x + 1.04 * x ^ (1 / 3 : ℝ) +
       1.4 * x ^ (1 / 4 : ℝ) + 2 * x ^ (1 / 5 : ℝ) * Real.log x +
       2 * x ^ (1 / 3 : ℝ) * Real.log x) / Real.sqrt x ≤ 3.0 := by
    have hx6_eq : x ^ (1 / 3 : ℝ) / Real.sqrt x = (x ^ (1 / 6 : ℝ))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hx_pos, ← Real.rpow_neg hx_pos.le]; congr 1; norm_num
    have hx4_eq : x ^ (1 / 4 : ℝ) / Real.sqrt x = (x ^ (1 / 4 : ℝ))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hx_pos, ← Real.rpow_neg hx_pos.le]; congr 1; norm_num
    have hx10_eq : x ^ (1 / 5 : ℝ) / Real.sqrt x = (x ^ (3 / 10 : ℝ))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hx_pos, ← Real.rpow_neg hx_pos.le]; congr 1; norm_num
    have p1 : 1.04 * (x ^ (1 / 6 : ℝ))⁻¹ ≤ 1.04 / 155 := by
      rw [← div_eq_mul_inv]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs6_x
    have p2 : 1.4 * (x ^ (1 / 4 : ℝ))⁻¹ ≤ 1.4 / 3000 := by
      rw [← div_eq_mul_inv]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs4_x
    have p3 : 2 * Real.log x * (x ^ (1 / 6 : ℝ))⁻¹ ≤ 2 * (32.332 / 155) := by
      have h1 : Real.log x0 / x0 ^ (1 / 6 : ℝ) ≤ 32.332 / 155 := div_le_div₀ (by positivity) hlogx0_hi (by norm_num) hs6_x0
      rw [mul_assoc, ← div_eq_mul_inv]
      have h2 := hanti_16.trans h1
      linarith only [h2]
    have p4 : 2 * Real.log x * (x ^ (3 / 10 : ℝ))⁻¹ ≤ 2 * (32.332 / 16000) := by
      have h1 : Real.log x0 / x0 ^ (3 / 10 : ℝ) ≤ 32.332 / 16000 := div_le_div₀ (by positivity) hlogx0_hi (by norm_num) hs10_x0
      rw [mul_assoc, ← div_eq_mul_inv]
      have h2 := hanti_310.trans h1
      linarith only [h2]
    have hsplit_div :
        ((Real.log 4 + 1.008) * Real.sqrt x + 1.04 * x ^ (1 / 3 : ℝ) +
         1.4 * x ^ (1 / 4 : ℝ) + 2 * x ^ (1 / 5 : ℝ) * Real.log x +
         2 * x ^ (1 / 3 : ℝ) * Real.log x) / Real.sqrt x =
        (Real.log 4 + 1.008) + 1.04 * (x ^ (1 / 3 : ℝ) / Real.sqrt x) +
        1.4 * (x ^ (1 / 4 : ℝ) / Real.sqrt x) +
        2 * Real.log x * (x ^ (1 / 5 : ℝ) / Real.sqrt x) +
        2 * Real.log x * (x ^ (1 / 3 : ℝ) / Real.sqrt x) := by
      field_simp [(Real.sqrt_pos.mpr hx_pos).ne']
    rw [hsplit_div, hx6_eq, hx4_eq, hx10_eq]
    norm_num at p1 p2 p3 p4 hl4_bnd ⊢
    linarith only [hl4_bnd, p1, p2, p3, p4]
  -- Wait: 3.0 * 32.332 / 10488088 * 3360 = 0.0311! Let's check exact sum <= 1!
  have hth_mul_log :
      ((Real.log 4 + 1.008) * Real.sqrt x + 1.04 * x ^ (1 / 3 : ℝ) +
       1.4 * x ^ (1 / 4 : ℝ) + 2 * x ^ (1 / 5 : ℝ) * Real.log x +
       2 * x ^ (1 / 3 : ℝ) * Real.log x) / Real.sqrt x * (Real.log x / Real.sqrt x) ≤
      3.0 * (32.332 / 10488088) := by
    have h1 : 0 ≤ Real.log x / Real.sqrt x := by positivity
    have h2 : 0 ≤ ((Real.log 4 + 1.008) * Real.sqrt x + 1.04 * x ^ (1 / 3 : ℝ) +
       1.4 * x ^ (1 / 4 : ℝ) + 2 * x ^ (1 / 5 : ℝ) * Real.log x +
       2 * x ^ (1 / 3 : ℝ) * Real.log x) / Real.sqrt x := by positivity
    exact mul_le_mul hth_sub_bnd hlog_div_sq h1 (by norm_num)
  have hratio : 3360 * (((Real.log x) ^ 3 / Real.sqrt x / (8 * Real.pi) +
      Real.log (d : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) / (2 * Real.pi) +
      (3 / 4 : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) +
      (1 / 2 : ℝ) * Real.log (d : ℝ) * (Real.log x / Real.sqrt x)) +
      ((Real.log 4 + 1.008) * Real.sqrt x + 1.04 * x ^ (1 / 3 : ℝ) +
       1.4 * x ^ (1 / 4 : ℝ) + 2 * x ^ (1 / 5 : ℝ) * Real.log x +
       2 * x ^ (1 / 3 : ℝ) * Real.log x) / Real.sqrt x * (Real.log x / Real.sqrt x)) ≤ 1 := by
    linarith only [ht1, ht2, ht3, ht4, hth_mul_log]
  have hsqx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hden_pos : 0 < (3360 : ℝ) * Real.log x := by positivity
  have hgm_le : Real.sqrt x * ((Real.log x) ^ 2 / (8 * Real.pi) +
      Real.log (d : ℝ) * Real.log x / (2 * Real.pi) +
      (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (d : ℝ)) +
      ((Real.log 4 + 1.008) * Real.sqrt x + 1.04 * x ^ (1 / 3 : ℝ) +
       1.4 * x ^ (1 / 4 : ℝ) + 2 * x ^ (1 / 5 : ℝ) * Real.log x +
       2 * x ^ (1 / 3 : ℝ) * Real.log x) ≤ x / ((3360 : ℝ) * Real.log x) := by
    rw [le_div_iff₀ hden_pos]
    have hsq2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
    have hlhs : (Real.sqrt x * ((Real.log x) ^ 2 / (8 * Real.pi) +
        Real.log (d : ℝ) * Real.log x / (2 * Real.pi) +
        (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (d : ℝ)) +
        ((Real.log 4 + 1.008) * Real.sqrt x + 1.04 * x ^ (1 / 3 : ℝ) +
         1.4 * x ^ (1 / 4 : ℝ) + 2 * x ^ (1 / 5 : ℝ) * Real.log x +
         2 * x ^ (1 / 3 : ℝ) * Real.log x)) * ((3360 : ℝ) * Real.log x) =
        x * (3360 * (((Real.log x) ^ 3 / Real.sqrt x / (8 * Real.pi) +
          Real.log (d : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) / (2 * Real.pi) +
          (3 / 4 : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) +
          (1 / 2 : ℝ) * Real.log (d : ℝ) * (Real.log x / Real.sqrt x)) +
          ((Real.log 4 + 1.008) * Real.sqrt x + 1.04 * x ^ (1 / 3 : ℝ) +
           1.4 * x ^ (1 / 4 : ℝ) + 2 * x ^ (1 / 5 : ℝ) * Real.log x +
           2 * x ^ (1 / 3 : ℝ) * Real.log x) / Real.sqrt x * (Real.log x / Real.sqrt x))) := by
      field_simp [hsqx_pos.ne', Real.pi_ne_zero]
      nlinarith only [hsq2]
    rw [hlhs]
    nlinarith only [hratio, hx_pos]
  have hgm' : |psiAP x d a - x / (d.totient : ℝ)| ≤ Real.sqrt x * ((Real.log x) ^ 2 / (8 * Real.pi) +
      Real.log (d : ℝ) * Real.log x / (2 * Real.pi) +
      (3 / 4 : ℝ) * Real.log x + (1 / 2 : ℝ) * Real.log (d : ℝ)) := hgm
  linarith only [hgm', hgm_le]


private lemma slab_point_ok {lo sd : ℕ} (hlo12 : 1000000000000 ≤ lo) (hsd : 3360 < sd)
    {n : ℕ} (hn : lo ≤ n)
    (hpt : (Real.log 4 + 1.008) +
        1.04 * (lo : ℝ) ^ (-(1 / 6 : ℝ)) +
        1.4 * (lo : ℝ) ^ (-(1 / 4 : ℝ)) +
        2 * (Real.log (lo : ℝ) / (lo : ℝ) ^ (3 / 10 : ℝ)) +
        2 * (Real.log (lo : ℝ) / (lo : ℝ) ^ (1 / 6 : ℝ)) +
        Real.log (lo : ℝ) / Real.sqrt (lo : ℝ) ≤
        (1 / 3360 - 1 / (sd : ℝ)) * (Real.sqrt (lo : ℝ) / Real.log (lo : ℝ))) :
    (n : ℝ) / ((sd : ℝ) * Real.log (n : ℝ)) ≤
      (n : ℝ) / ((3360 : ℝ) * Real.log (n : ℝ)) -
        ((Real.log 4 + 1.008) * Real.sqrt (n : ℝ) +
         1.04 * (n : ℝ) ^ (1 / 3 : ℝ) +
         1.4 * (n : ℝ) ^ (1 / 4 : ℝ) +
         2 * (n : ℝ) ^ (1 / 5 : ℝ) * Real.log (n : ℝ) +
         2 * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ)) - Real.log (n : ℝ) := by
  set l : ℝ := (lo : ℝ)
  set x : ℝ := (n : ℝ)
  have hl12 : (1000000000000 : ℝ) ≤ l := by dsimp [l]; exact_mod_cast hlo12
  have hlx : l ≤ x := by dsimp [l, x]; exact_mod_cast hn
  have hl0 : 0 < l := by linarith
  have hx0 : 0 < x := by linarith
  have hlogl_ge27 : (27 : ℝ) ≤ Real.log l := by
    have hlog12 : (27 : ℝ) ≤ Real.log (1000000000000 : ℝ) := by
      have hb := (logLo_le_log_le_logHi (n := 1000000000000) (by norm_num)).1
      have hk : 27000000 ≤ logLo 1000000000000 := by decide +kernel
      have hkR : (27000000 : ℝ) ≤ logLo 1000000000000 := by exact_mod_cast hk
      linarith only [hb, hkR]
    exact hlog12.trans (Real.log_le_log (by norm_num) hl12)
  have hlogx_pos : 0 < Real.log x := by
    have := Real.log_le_log hl0 hlx
    linarith only [hlogl_ge27, this]
  have hlogl_pos : 0 < Real.log l := by linarith
  have hsx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsl_pos : 0 < Real.sqrt l := Real.sqrt_pos.mpr hl0
  have h1 : x ^ (-(1 / 6 : ℝ)) ≤ l ^ (-(1 / 6 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hl0 hlx (by norm_num)
  have h2 : x ^ (-(1 / 4 : ℝ)) ≤ l ^ (-(1 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hl0 hlx (by norm_num)
  have h3 : Real.log x / x ^ (3 / 10 : ℝ) ≤ Real.log l / l ^ (3 / 10 : ℝ) :=
    log_div_rpow_antitone4 (by norm_num) hl0 (by linarith only [hlogl_ge27]) hlx
  have h4 : Real.log x / x ^ (1 / 6 : ℝ) ≤ Real.log l / l ^ (1 / 6 : ℝ) :=
    log_div_rpow_antitone4 (by norm_num) hl0 (by linarith only [hlogl_ge27]) hlx
  have h5 : Real.log x / Real.sqrt x ≤ Real.log l / Real.sqrt l := by
    simpa only [pow_one] using
      log_pow_div_sqrt_antitone (k := 1) le_rfl hl0 (by push_cast; linarith only [hlogl_ge27]) hlx
  have hrhs_mono : Real.sqrt l / Real.log l ≤ Real.sqrt x / Real.log x := by
    rw [div_le_div_iff₀ hlogl_pos hlogx_pos]
    have hdiv := (div_le_div_iff₀ hsx_pos hsl_pos).mp h5
    linarith only [hdiv]
  have hcoef_pos : (0 : ℝ) ≤ 1 / 3360 - 1 / (sd : ℝ) := by
    have hsdR : (3360 : ℝ) < (sd : ℝ) := by exact_mod_cast hsd
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3360) hsdR.le
    linarith
  have hscaled :
      (Real.log 4 + 1.008) + 1.04 * x ^ (-(1 / 6 : ℝ)) + 1.4 * x ^ (-(1 / 4 : ℝ)) +
        2 * (Real.log x / x ^ (3 / 10 : ℝ)) + 2 * (Real.log x / x ^ (1 / 6 : ℝ)) +
        Real.log x / Real.sqrt x ≤
      (1 / 3360 - 1 / (sd : ℝ)) * (Real.sqrt x / Real.log x) := by
    have hm1 := mul_le_mul_of_nonneg_left hrhs_mono hcoef_pos
    linarith only [hpt, h1, h2, h3, h4, h5, hm1]
  have hmul := mul_le_mul_of_nonneg_left hscaled hsx_pos.le
  have hsx_13 : Real.sqrt x * x ^ (-(1 / 6 : ℝ)) = x ^ (1 / 3 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx0]; congr 1; norm_num
  have hsx_14 : Real.sqrt x * x ^ (-(1 / 4 : ℝ)) = x ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx0]; congr 1; norm_num
  have hsx_15 : Real.sqrt x * (Real.log x / x ^ (3 / 10 : ℝ)) = x ^ (1 / 5 : ℝ) * Real.log x := by
    have hsx_eq : Real.sqrt x / x ^ (3 / 10 : ℝ) = x ^ (1 / 5 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hx0]; congr 1; norm_num
    calc Real.sqrt x * (Real.log x / x ^ (3 / 10 : ℝ)) = (Real.sqrt x / x ^ (3 / 10 : ℝ)) * Real.log x := by ring
      _ = x ^ (1 / 5 : ℝ) * Real.log x := by rw [hsx_eq]
  have hsx_13l : Real.sqrt x * (Real.log x / x ^ (1 / 6 : ℝ)) = x ^ (1 / 3 : ℝ) * Real.log x := by
    have hsx_eq : Real.sqrt x / x ^ (1 / 6 : ℝ) = x ^ (1 / 3 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hx0]; congr 1; norm_num
    calc Real.sqrt x * (Real.log x / x ^ (1 / 6 : ℝ)) = (Real.sqrt x / x ^ (1 / 6 : ℝ)) * Real.log x := by ring
      _ = x ^ (1 / 3 : ℝ) * Real.log x := by rw [hsx_eq]
  have hsx_l : Real.sqrt x * (Real.log x / Real.sqrt x) = Real.log x := by
    field_simp [hsx_pos.ne']
  have hsx_rhs : Real.sqrt x * ((1 / 3360 - 1 / (sd : ℝ)) * (Real.sqrt x / Real.log x)) =
      x / (3360 * Real.log x) - x / ((sd : ℝ) * Real.log x) := by
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
    have hsd_ne : (sd : ℝ) ≠ 0 := by exact_mod_cast (by omega : sd ≠ 0)
    field_simp [hlogx_pos.ne', hsd_ne]
    nlinarith only [hsq]
  have hdist : Real.sqrt x * ((Real.log 4 + 1.008) + 1.04 * x ^ (-(1 / 6 : ℝ)) +
      1.4 * x ^ (-(1 / 4 : ℝ)) + 2 * (Real.log x / x ^ (3 / 10 : ℝ)) +
      2 * (Real.log x / x ^ (1 / 6 : ℝ)) + Real.log x / Real.sqrt x) =
      (Real.log 4 + 1.008) * Real.sqrt x + 1.04 * x ^ (1 / 3 : ℝ) +
      1.4 * x ^ (1 / 4 : ℝ) + 2 * x ^ (1 / 5 : ℝ) * Real.log x +
      2 * x ^ (1 / 3 : ℝ) * Real.log x + Real.log x := by
    linarith only [hsx_13, hsx_14, hsx_15, hsx_13l, hsx_l,
      show Real.sqrt x * ((Real.log 4 + 1.008) + 1.04 * x ^ (-(1 / 6 : ℝ)) +
          1.4 * x ^ (-(1 / 4 : ℝ)) + 2 * (Real.log x / x ^ (3 / 10 : ℝ)) +
          2 * (Real.log x / x ^ (1 / 6 : ℝ)) + Real.log x / Real.sqrt x) =
        (Real.log 4 + 1.008) * Real.sqrt x + 1.04 * (Real.sqrt x * x ^ (-(1 / 6 : ℝ))) +
          1.4 * (Real.sqrt x * x ^ (-(1 / 4 : ℝ))) + 2 * (Real.sqrt x * (Real.log x / x ^ (3 / 10 : ℝ))) +
          2 * (Real.sqrt x * (Real.log x / x ^ (1 / 6 : ℝ))) + Real.sqrt x * (Real.log x / Real.sqrt x) by ring]
  rw [hdist, hsx_rhs] at hmul
  linarith only [hmul]

private lemma slab_0 {n : ℕ} (hn : 1000000000000 ≤ n) :
    (n : ℝ) / ((4645 : ℝ) * Real.log (n : ℝ)) ≤
      (n : ℝ) / ((3360 : ℝ) * Real.log (n : ℝ)) -
        ((Real.log 4 + 1.008) * Real.sqrt (n : ℝ) +
         1.04 * (n : ℝ) ^ (1 / 3 : ℝ) +
         1.4 * (n : ℝ) ^ (1 / 4 : ℝ) +
         2 * (n : ℝ) ^ (1 / 5 : ℝ) * Real.log (n : ℝ) +
         2 * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ)) - Real.log (n : ℝ) := by
  refine slab_point_ok (lo := 1000000000000) (sd := 4645) (by decide) (by decide) hn ?_
  have hlog4 : Real.log (4 : ℝ) ≤ (logHi 4 : ℝ) / 1000000 := by
    simpa using (logLo_le_log_le_logHi (n := 4) (by norm_num)).2
  have hlog4n : Real.log (4 : ℝ) ≤ 1386296 / 1000000 := by
    have hk : logHi 4 ≤ 1386296 := by decide +kernel
    have hkR : (logHi 4 : ℝ) ≤ 1386296 := by exact_mod_cast hk
    linarith only [hlog4, hkR]
  have hloglo : Real.log (1000000000000 : ℝ) ≤ 27631054 / 1000000 := by
    have hb := (logLo_le_log_le_logHi (n := 1000000000000) (by norm_num)).2
    have hk : logHi 1000000000000 ≤ 27631054 := by decide +kernel
    have hkR : (logHi 1000000000000 : ℝ) ≤ 27631054 := by exact_mod_cast hk
    linarith only [hb, hkR]
  have hloglo_pos : 0 < Real.log (1000000000000 : ℝ) := Real.log_pos (by norm_num)
  have hsq : (1000000 : ℝ) ≤ Real.sqrt (1000000000000 : ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
  have hr16 : (10000 / 100 : ℝ) ≤ (1000000000000 : ℝ) ^ (1 / 6 : ℝ) := by
    rw [← Real.rpow_le_rpow_iff (by norm_num) (by positivity) (by norm_num : (0 : ℝ) < 6)]
    rw [← Real.rpow_mul (by norm_num), show (1 / 6 : ℝ) * 6 = (1 : ℝ) by norm_num, Real.rpow_one]
    norm_num
  have hr14 : (100000 / 100 : ℝ) ≤ (1000000000000 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_le_rpow_iff (by norm_num) (by positivity) (by norm_num : (0 : ℝ) < 4)]
    rw [← Real.rpow_mul (by norm_num), show (1 / 4 : ℝ) * 4 = (1 : ℝ) by norm_num, Real.rpow_one]
    norm_num
  have hr310 : (398107 / 100 : ℝ) ≤ (1000000000000 : ℝ) ^ (3 / 10 : ℝ) := by
    rw [← Real.rpow_le_rpow_iff (by norm_num) (by positivity) (by norm_num : (0 : ℝ) < 10)]
    rw [← Real.rpow_mul (by norm_num), show (3 / 10 : ℝ) * 10 = (3 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  have hi16 : (1000000000000 : ℝ) ^ (-(1 / 6 : ℝ)) ≤ 100 / 10000 := by
    rw [Real.rpow_neg (by norm_num), inv_le_iff_one_le_mul₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hr16 (by norm_num : (0 : ℝ) ≤ (100 / 10000))
    linarith only [h1, show (100 / 10000 : ℝ) * (10000 / 100) = 1 by norm_num]
  have hi14 : (1000000000000 : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 100 / 100000 := by
    rw [Real.rpow_neg (by norm_num), inv_le_iff_one_le_mul₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hr14 (by norm_num : (0 : ℝ) ≤ (100 / 100000))
    linarith only [h1, show (100 / 100000 : ℝ) * (100000 / 100) = 1 by norm_num]
  have hi310 : Real.log (1000000000000 : ℝ) / (1000000000000 : ℝ) ^ (3 / 10 : ℝ) ≤ (27631054 / 1000000) * (100 / 398107) := by
    calc Real.log (1000000000000 : ℝ) / (1000000000000 : ℝ) ^ (3 / 10 : ℝ)
        ≤ (27631054 / 1000000) / (1000000000000 : ℝ) ^ (3 / 10 : ℝ) := by gcongr
      _ ≤ (27631054 / 1000000) / (398107 / 100) := by gcongr
      _ = (27631054 / 1000000) * (100 / 398107) := by ring
  have hi16l : Real.log (1000000000000 : ℝ) / (1000000000000 : ℝ) ^ (1 / 6 : ℝ) ≤ (27631054 / 1000000) * (100 / 10000) := by
    calc Real.log (1000000000000 : ℝ) / (1000000000000 : ℝ) ^ (1 / 6 : ℝ)
        ≤ (27631054 / 1000000) / (1000000000000 : ℝ) ^ (1 / 6 : ℝ) := by gcongr
      _ ≤ (27631054 / 1000000) / (10000 / 100) := by gcongr
      _ = (27631054 / 1000000) * (100 / 10000) := by ring
  have hisq : Real.log (1000000000000 : ℝ) / Real.sqrt (1000000000000 : ℝ) ≤ (27631054 / 1000000) / 1000000 := by
    calc Real.log (1000000000000 : ℝ) / Real.sqrt (1000000000000 : ℝ)
        ≤ (27631054 / 1000000) / Real.sqrt (1000000000000 : ℝ) := by gcongr
      _ ≤ (27631054 / 1000000) / 1000000 := by gcongr
  have hrec : (1000000 : ℝ) / (27631054 / 1000000) ≤ Real.sqrt (1000000000000 : ℝ) / Real.log (1000000000000 : ℝ) := by
    calc (1000000 : ℝ) / (27631054 / 1000000)
        ≤ Real.sqrt (1000000000000 : ℝ) / (27631054 / 1000000) := by gcongr
      _ ≤ Real.sqrt (1000000000000 : ℝ) / Real.log (1000000000000 : ℝ) := by gcongr
  have hcomb : (1386296 / 1000000 + 1.008) + 1.04 * (100 / 10000) + 1.4 * (100 / 100000) +
      2 * ((27631054 / 1000000) * (100 / 398107)) + 2 * ((27631054 / 1000000) * (100 / 10000)) +
      (27631054 / 1000000) / 1000000 ≤ (1 / 3360 - 1 / (4645 : ℝ)) * (1000000 / (27631054 / 1000000)) := by norm_num
  have hr1 : 0 ≤ (1 / 3360 - 1 / (4645 : ℝ)) := by norm_num
  have hr2 := mul_le_mul_of_nonneg_left hrec hr1
  linarith only [hlog4n, hi16, hi14, hi310, hi16l, hisq, hcomb, hr2]

private lemma slab_1 {n : ℕ} (hn : 1200000000000 ≤ n) :
    (n : ℝ) / ((4500 : ℝ) * Real.log (n : ℝ)) ≤
      (n : ℝ) / ((3360 : ℝ) * Real.log (n : ℝ)) -
        ((Real.log 4 + 1.008) * Real.sqrt (n : ℝ) +
         1.04 * (n : ℝ) ^ (1 / 3 : ℝ) +
         1.4 * (n : ℝ) ^ (1 / 4 : ℝ) +
         2 * (n : ℝ) ^ (1 / 5 : ℝ) * Real.log (n : ℝ) +
         2 * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ)) - Real.log (n : ℝ) := by
  refine slab_point_ok (lo := 1200000000000) (sd := 4500) (by decide) (by decide) hn ?_
  have hlog4 : Real.log (4 : ℝ) ≤ (logHi 4 : ℝ) / 1000000 := by
    simpa using (logLo_le_log_le_logHi (n := 4) (by norm_num)).2
  have hlog4n : Real.log (4 : ℝ) ≤ 1386296 / 1000000 := by
    have hk : logHi 4 ≤ 1386296 := by decide +kernel
    have hkR : (logHi 4 : ℝ) ≤ 1386296 := by exact_mod_cast hk
    linarith only [hlog4, hkR]
  have hloglo : Real.log (1200000000000 : ℝ) ≤ 27813379 / 1000000 := by
    have hb := (logLo_le_log_le_logHi (n := 1200000000000) (by norm_num)).2
    have hk : logHi 1200000000000 ≤ 27813379 := by decide +kernel
    have hkR : (logHi 1200000000000 : ℝ) ≤ 27813379 := by exact_mod_cast hk
    linarith only [hb, hkR]
  have hloglo_pos : 0 < Real.log (1200000000000 : ℝ) := Real.log_pos (by norm_num)
  have hsq : (1095445 : ℝ) ≤ Real.sqrt (1200000000000 : ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
  have hr16 : (10308 / 100 : ℝ) ≤ (1200000000000 : ℝ) ^ (1 / 6 : ℝ) := by
    rw [← Real.rpow_le_rpow_iff (by norm_num) (by positivity) (by norm_num : (0 : ℝ) < 6)]
    rw [← Real.rpow_mul (by norm_num), show (1 / 6 : ℝ) * 6 = (1 : ℝ) by norm_num, Real.rpow_one]
    norm_num
  have hr14 : (104663 / 100 : ℝ) ≤ (1200000000000 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_le_rpow_iff (by norm_num) (by positivity) (by norm_num : (0 : ℝ) < 4)]
    rw [← Real.rpow_mul (by norm_num), show (1 / 4 : ℝ) * 4 = (1 : ℝ) by norm_num, Real.rpow_one]
    norm_num
  have hr310 : (420488 / 100 : ℝ) ≤ (1200000000000 : ℝ) ^ (3 / 10 : ℝ) := by
    rw [← Real.rpow_le_rpow_iff (by norm_num) (by positivity) (by norm_num : (0 : ℝ) < 10)]
    rw [← Real.rpow_mul (by norm_num), show (3 / 10 : ℝ) * 10 = (3 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  have hi16 : (1200000000000 : ℝ) ^ (-(1 / 6 : ℝ)) ≤ 100 / 10308 := by
    rw [Real.rpow_neg (by norm_num), inv_le_iff_one_le_mul₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hr16 (by norm_num : (0 : ℝ) ≤ (100 / 10308))
    linarith only [h1, show (100 / 10308 : ℝ) * (10308 / 100) = 1 by norm_num]
  have hi14 : (1200000000000 : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 100 / 104663 := by
    rw [Real.rpow_neg (by norm_num), inv_le_iff_one_le_mul₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hr14 (by norm_num : (0 : ℝ) ≤ (100 / 104663))
    linarith only [h1, show (100 / 104663 : ℝ) * (104663 / 100) = 1 by norm_num]
  have hi310 : Real.log (1200000000000 : ℝ) / (1200000000000 : ℝ) ^ (3 / 10 : ℝ) ≤ (27813379 / 1000000) * (100 / 420488) := by
    calc Real.log (1200000000000 : ℝ) / (1200000000000 : ℝ) ^ (3 / 10 : ℝ)
        ≤ (27813379 / 1000000) / (1200000000000 : ℝ) ^ (3 / 10 : ℝ) := by gcongr
      _ ≤ (27813379 / 1000000) / (420488 / 100) := by gcongr
      _ = (27813379 / 1000000) * (100 / 420488) := by ring
  have hi16l : Real.log (1200000000000 : ℝ) / (1200000000000 : ℝ) ^ (1 / 6 : ℝ) ≤ (27813379 / 1000000) * (100 / 10308) := by
    calc Real.log (1200000000000 : ℝ) / (1200000000000 : ℝ) ^ (1 / 6 : ℝ)
        ≤ (27813379 / 1000000) / (1200000000000 : ℝ) ^ (1 / 6 : ℝ) := by gcongr
      _ ≤ (27813379 / 1000000) / (10308 / 100) := by gcongr
      _ = (27813379 / 1000000) * (100 / 10308) := by ring
  have hisq : Real.log (1200000000000 : ℝ) / Real.sqrt (1200000000000 : ℝ) ≤ (27813379 / 1000000) / 1095445 := by
    calc Real.log (1200000000000 : ℝ) / Real.sqrt (1200000000000 : ℝ)
        ≤ (27813379 / 1000000) / Real.sqrt (1200000000000 : ℝ) := by gcongr
      _ ≤ (27813379 / 1000000) / 1095445 := by gcongr
  have hrec : (1095445 : ℝ) / (27813379 / 1000000) ≤ Real.sqrt (1200000000000 : ℝ) / Real.log (1200000000000 : ℝ) := by
    calc (1095445 : ℝ) / (27813379 / 1000000)
        ≤ Real.sqrt (1200000000000 : ℝ) / (27813379 / 1000000) := by gcongr
      _ ≤ Real.sqrt (1200000000000 : ℝ) / Real.log (1200000000000 : ℝ) := by gcongr
  have hcomb : (1386296 / 1000000 + 1.008) + 1.04 * (100 / 10308) + 1.4 * (100 / 104663) +
      2 * ((27813379 / 1000000) * (100 / 420488)) + 2 * ((27813379 / 1000000) * (100 / 10308)) +
      (27813379 / 1000000) / 1095445 ≤ (1 / 3360 - 1 / (4500 : ℝ)) * (1095445 / (27813379 / 1000000)) := by norm_num
  have hr1 : 0 ≤ (1 / 3360 - 1 / (4500 : ℝ)) := by norm_num
  have hr2 := mul_le_mul_of_nonneg_left hrec hr1
  linarith only [hlog4n, hi16, hi14, hi310, hi16l, hisq, hcomb, hr2]

private lemma slab_2 {n : ℕ} (hn : 1500000000000 ≤ n) :
    (n : ℝ) / ((4345 : ℝ) * Real.log (n : ℝ)) ≤
      (n : ℝ) / ((3360 : ℝ) * Real.log (n : ℝ)) -
        ((Real.log 4 + 1.008) * Real.sqrt (n : ℝ) +
         1.04 * (n : ℝ) ^ (1 / 3 : ℝ) +
         1.4 * (n : ℝ) ^ (1 / 4 : ℝ) +
         2 * (n : ℝ) ^ (1 / 5 : ℝ) * Real.log (n : ℝ) +
         2 * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ)) - Real.log (n : ℝ) := by
  refine slab_point_ok (lo := 1500000000000) (sd := 4345) (by decide) (by decide) hn ?_
  have hlog4 : Real.log (4 : ℝ) ≤ (logHi 4 : ℝ) / 1000000 := by
    simpa using (logLo_le_log_le_logHi (n := 4) (by norm_num)).2
  have hlog4n : Real.log (4 : ℝ) ≤ 1386296 / 1000000 := by
    have hk : logHi 4 ≤ 1386296 := by decide +kernel
    have hkR : (logHi 4 : ℝ) ≤ 1386296 := by exact_mod_cast hk
    linarith only [hlog4, hkR]
  have hloglo : Real.log (1500000000000 : ℝ) ≤ 28036521 / 1000000 := by
    have hb := (logLo_le_log_le_logHi (n := 1500000000000) (by norm_num)).2
    have hk : logHi 1500000000000 ≤ 28036521 := by decide +kernel
    have hkR : (logHi 1500000000000 : ℝ) ≤ 28036521 := by exact_mod_cast hk
    linarith only [hb, hkR]
  have hloglo_pos : 0 < Real.log (1500000000000 : ℝ) := Real.log_pos (by norm_num)
  have hsq : (1224744 : ℝ) ≤ Real.sqrt (1500000000000 : ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
  have hr16 : (10699 / 100 : ℝ) ≤ (1500000000000 : ℝ) ^ (1 / 6 : ℝ) := by
    rw [← Real.rpow_le_rpow_iff (by norm_num) (by positivity) (by norm_num : (0 : ℝ) < 6)]
    rw [← Real.rpow_mul (by norm_num), show (1 / 6 : ℝ) * 6 = (1 : ℝ) by norm_num, Real.rpow_one]
    norm_num
  have hr14 : (110668 / 100 : ℝ) ≤ (1500000000000 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_le_rpow_iff (by norm_num) (by positivity) (by norm_num : (0 : ℝ) < 4)]
    rw [← Real.rpow_mul (by norm_num), show (1 / 4 : ℝ) * 4 = (1 : ℝ) by norm_num, Real.rpow_one]
    norm_num
  have hr310 : (449601 / 100 : ℝ) ≤ (1500000000000 : ℝ) ^ (3 / 10 : ℝ) := by
    rw [← Real.rpow_le_rpow_iff (by norm_num) (by positivity) (by norm_num : (0 : ℝ) < 10)]
    rw [← Real.rpow_mul (by norm_num), show (3 / 10 : ℝ) * 10 = (3 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  have hi16 : (1500000000000 : ℝ) ^ (-(1 / 6 : ℝ)) ≤ 100 / 10699 := by
    rw [Real.rpow_neg (by norm_num), inv_le_iff_one_le_mul₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hr16 (by norm_num : (0 : ℝ) ≤ (100 / 10699))
    linarith only [h1, show (100 / 10699 : ℝ) * (10699 / 100) = 1 by norm_num]
  have hi14 : (1500000000000 : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 100 / 110668 := by
    rw [Real.rpow_neg (by norm_num), inv_le_iff_one_le_mul₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hr14 (by norm_num : (0 : ℝ) ≤ (100 / 110668))
    linarith only [h1, show (100 / 110668 : ℝ) * (110668 / 100) = 1 by norm_num]
  have hi310 : Real.log (1500000000000 : ℝ) / (1500000000000 : ℝ) ^ (3 / 10 : ℝ) ≤ (28036521 / 1000000) * (100 / 449601) := by
    calc Real.log (1500000000000 : ℝ) / (1500000000000 : ℝ) ^ (3 / 10 : ℝ)
        ≤ (28036521 / 1000000) / (1500000000000 : ℝ) ^ (3 / 10 : ℝ) := by gcongr
      _ ≤ (28036521 / 1000000) / (449601 / 100) := by gcongr
      _ = (28036521 / 1000000) * (100 / 449601) := by ring
  have hi16l : Real.log (1500000000000 : ℝ) / (1500000000000 : ℝ) ^ (1 / 6 : ℝ) ≤ (28036521 / 1000000) * (100 / 10699) := by
    calc Real.log (1500000000000 : ℝ) / (1500000000000 : ℝ) ^ (1 / 6 : ℝ)
        ≤ (28036521 / 1000000) / (1500000000000 : ℝ) ^ (1 / 6 : ℝ) := by gcongr
      _ ≤ (28036521 / 1000000) / (10699 / 100) := by gcongr
      _ = (28036521 / 1000000) * (100 / 10699) := by ring
  have hisq : Real.log (1500000000000 : ℝ) / Real.sqrt (1500000000000 : ℝ) ≤ (28036521 / 1000000) / 1224744 := by
    calc Real.log (1500000000000 : ℝ) / Real.sqrt (1500000000000 : ℝ)
        ≤ (28036521 / 1000000) / Real.sqrt (1500000000000 : ℝ) := by gcongr
      _ ≤ (28036521 / 1000000) / 1224744 := by gcongr
  have hrec : (1224744 : ℝ) / (28036521 / 1000000) ≤ Real.sqrt (1500000000000 : ℝ) / Real.log (1500000000000 : ℝ) := by
    calc (1224744 : ℝ) / (28036521 / 1000000)
        ≤ Real.sqrt (1500000000000 : ℝ) / (28036521 / 1000000) := by gcongr
      _ ≤ Real.sqrt (1500000000000 : ℝ) / Real.log (1500000000000 : ℝ) := by gcongr
  have hcomb : (1386296 / 1000000 + 1.008) + 1.04 * (100 / 10699) + 1.4 * (100 / 110668) +
      2 * ((28036521 / 1000000) * (100 / 449601)) + 2 * ((28036521 / 1000000) * (100 / 10699)) +
      (28036521 / 1000000) / 1224744 ≤ (1 / 3360 - 1 / (4345 : ℝ)) * (1224744 / (28036521 / 1000000)) := by norm_num
  have hr1 : 0 ≤ (1 / 3360 - 1 / (4345 : ℝ)) := by norm_num
  have hr2 := mul_le_mul_of_nonneg_left hrec hr1
  linarith only [hlog4n, hi16, hi14, hi310, hi16l, hisq, hcomb, hr2]

private lemma slab_3 {n : ℕ} (hn : 2000000000000 ≤ n) :
    (n : ℝ) / ((4185 : ℝ) * Real.log (n : ℝ)) ≤
      (n : ℝ) / ((3360 : ℝ) * Real.log (n : ℝ)) -
        ((Real.log 4 + 1.008) * Real.sqrt (n : ℝ) +
         1.04 * (n : ℝ) ^ (1 / 3 : ℝ) +
         1.4 * (n : ℝ) ^ (1 / 4 : ℝ) +
         2 * (n : ℝ) ^ (1 / 5 : ℝ) * Real.log (n : ℝ) +
         2 * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ)) - Real.log (n : ℝ) := by
  refine slab_point_ok (lo := 2000000000000) (sd := 4185) (by decide) (by decide) hn ?_
  have hlog4 : Real.log (4 : ℝ) ≤ (logHi 4 : ℝ) / 1000000 := by
    simpa using (logLo_le_log_le_logHi (n := 4) (by norm_num)).2
  have hlog4n : Real.log (4 : ℝ) ≤ 1386296 / 1000000 := by
    have hk : logHi 4 ≤ 1386296 := by decide +kernel
    have hkR : (logHi 4 : ℝ) ≤ 1386296 := by exact_mod_cast hk
    linarith only [hlog4, hkR]
  have hloglo : Real.log (2000000000000 : ℝ) ≤ 28324202 / 1000000 := by
    have hb := (logLo_le_log_le_logHi (n := 2000000000000) (by norm_num)).2
    have hk : logHi 2000000000000 ≤ 28324202 := by decide +kernel
    have hkR : (logHi 2000000000000 : ℝ) ≤ 28324202 := by exact_mod_cast hk
    linarith only [hb, hkR]
  have hloglo_pos : 0 < Real.log (2000000000000 : ℝ) := Real.log_pos (by norm_num)
  have hsq : (1414213 : ℝ) ≤ Real.sqrt (2000000000000 : ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
  have hr16 : (11224 / 100 : ℝ) ≤ (2000000000000 : ℝ) ^ (1 / 6 : ℝ) := by
    rw [← Real.rpow_le_rpow_iff (by norm_num) (by positivity) (by norm_num : (0 : ℝ) < 6)]
    rw [← Real.rpow_mul (by norm_num), show (1 / 6 : ℝ) * 6 = (1 : ℝ) by norm_num, Real.rpow_one]
    norm_num
  have hr14 : (118920 / 100 : ℝ) ≤ (2000000000000 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_le_rpow_iff (by norm_num) (by positivity) (by norm_num : (0 : ℝ) < 4)]
    rw [← Real.rpow_mul (by norm_num), show (1 / 4 : ℝ) * 4 = (1 : ℝ) by norm_num, Real.rpow_one]
    norm_num
  have hr310 : (490127 / 100 : ℝ) ≤ (2000000000000 : ℝ) ^ (3 / 10 : ℝ) := by
    rw [← Real.rpow_le_rpow_iff (by norm_num) (by positivity) (by norm_num : (0 : ℝ) < 10)]
    rw [← Real.rpow_mul (by norm_num), show (3 / 10 : ℝ) * 10 = (3 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  have hi16 : (2000000000000 : ℝ) ^ (-(1 / 6 : ℝ)) ≤ 100 / 11224 := by
    rw [Real.rpow_neg (by norm_num), inv_le_iff_one_le_mul₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hr16 (by norm_num : (0 : ℝ) ≤ (100 / 11224))
    linarith only [h1, show (100 / 11224 : ℝ) * (11224 / 100) = 1 by norm_num]
  have hi14 : (2000000000000 : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 100 / 118920 := by
    rw [Real.rpow_neg (by norm_num), inv_le_iff_one_le_mul₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hr14 (by norm_num : (0 : ℝ) ≤ (100 / 118920))
    linarith only [h1, show (100 / 118920 : ℝ) * (118920 / 100) = 1 by norm_num]
  have hi310 : Real.log (2000000000000 : ℝ) / (2000000000000 : ℝ) ^ (3 / 10 : ℝ) ≤ (28324202 / 1000000) * (100 / 490127) := by
    calc Real.log (2000000000000 : ℝ) / (2000000000000 : ℝ) ^ (3 / 10 : ℝ)
        ≤ (28324202 / 1000000) / (2000000000000 : ℝ) ^ (3 / 10 : ℝ) := by gcongr
      _ ≤ (28324202 / 1000000) / (490127 / 100) := by gcongr
      _ = (28324202 / 1000000) * (100 / 490127) := by ring
  have hi16l : Real.log (2000000000000 : ℝ) / (2000000000000 : ℝ) ^ (1 / 6 : ℝ) ≤ (28324202 / 1000000) * (100 / 11224) := by
    calc Real.log (2000000000000 : ℝ) / (2000000000000 : ℝ) ^ (1 / 6 : ℝ)
        ≤ (28324202 / 1000000) / (2000000000000 : ℝ) ^ (1 / 6 : ℝ) := by gcongr
      _ ≤ (28324202 / 1000000) / (11224 / 100) := by gcongr
      _ = (28324202 / 1000000) * (100 / 11224) := by ring
  have hisq : Real.log (2000000000000 : ℝ) / Real.sqrt (2000000000000 : ℝ) ≤ (28324202 / 1000000) / 1414213 := by
    calc Real.log (2000000000000 : ℝ) / Real.sqrt (2000000000000 : ℝ)
        ≤ (28324202 / 1000000) / Real.sqrt (2000000000000 : ℝ) := by gcongr
      _ ≤ (28324202 / 1000000) / 1414213 := by gcongr
  have hrec : (1414213 : ℝ) / (28324202 / 1000000) ≤ Real.sqrt (2000000000000 : ℝ) / Real.log (2000000000000 : ℝ) := by
    calc (1414213 : ℝ) / (28324202 / 1000000)
        ≤ Real.sqrt (2000000000000 : ℝ) / (28324202 / 1000000) := by gcongr
      _ ≤ Real.sqrt (2000000000000 : ℝ) / Real.log (2000000000000 : ℝ) := by gcongr
  have hcomb : (1386296 / 1000000 + 1.008) + 1.04 * (100 / 11224) + 1.4 * (100 / 118920) +
      2 * ((28324202 / 1000000) * (100 / 490127)) + 2 * ((28324202 / 1000000) * (100 / 11224)) +
      (28324202 / 1000000) / 1414213 ≤ (1 / 3360 - 1 / (4185 : ℝ)) * (1414213 / (28324202 / 1000000)) := by norm_num
  have hr1 : 0 ≤ (1 / 3360 - 1 / (4185 : ℝ)) := by norm_num
  have hr2 := mul_le_mul_of_nonneg_left hrec hr1
  linarith only [hlog4n, hi16, hi14, hi310, hi16l, hisq, hcomb, hr2]

private lemma slab_4 {n : ℕ} (hn : 4000000000000 ≤ n) :
    (n : ℝ) / ((3910 : ℝ) * Real.log (n : ℝ)) ≤
      (n : ℝ) / ((3360 : ℝ) * Real.log (n : ℝ)) -
        ((Real.log 4 + 1.008) * Real.sqrt (n : ℝ) +
         1.04 * (n : ℝ) ^ (1 / 3 : ℝ) +
         1.4 * (n : ℝ) ^ (1 / 4 : ℝ) +
         2 * (n : ℝ) ^ (1 / 5 : ℝ) * Real.log (n : ℝ) +
         2 * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ)) - Real.log (n : ℝ) := by
  refine slab_point_ok (lo := 4000000000000) (sd := 3910) (by decide) (by decide) hn ?_
  have hlog4 : Real.log (4 : ℝ) ≤ (logHi 4 : ℝ) / 1000000 := by
    simpa using (logLo_le_log_le_logHi (n := 4) (by norm_num)).2
  have hlog4n : Real.log (4 : ℝ) ≤ 1386296 / 1000000 := by
    have hk : logHi 4 ≤ 1386296 := by decide +kernel
    have hkR : (logHi 4 : ℝ) ≤ 1386296 := by exact_mod_cast hk
    linarith only [hlog4, hkR]
  have hloglo : Real.log (4000000000000 : ℝ) ≤ 29017350 / 1000000 := by
    have hb := (logLo_le_log_le_logHi (n := 4000000000000) (by norm_num)).2
    have hk : logHi 4000000000000 ≤ 29017350 := by decide +kernel
    have hkR : (logHi 4000000000000 : ℝ) ≤ 29017350 := by exact_mod_cast hk
    linarith only [hb, hkR]
  have hloglo_pos : 0 < Real.log (4000000000000 : ℝ) := Real.log_pos (by norm_num)
  have hsq : (2000000 : ℝ) ≤ Real.sqrt (4000000000000 : ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
  have hr16 : (12599 / 100 : ℝ) ≤ (4000000000000 : ℝ) ^ (1 / 6 : ℝ) := by
    rw [← Real.rpow_le_rpow_iff (by norm_num) (by positivity) (by norm_num : (0 : ℝ) < 6)]
    rw [← Real.rpow_mul (by norm_num), show (1 / 6 : ℝ) * 6 = (1 : ℝ) by norm_num, Real.rpow_one]
    norm_num
  have hr14 : (141421 / 100 : ℝ) ≤ (4000000000000 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_le_rpow_iff (by norm_num) (by positivity) (by norm_num : (0 : ℝ) < 4)]
    rw [← Real.rpow_mul (by norm_num), show (1 / 4 : ℝ) * 4 = (1 : ℝ) by norm_num, Real.rpow_one]
    norm_num
  have hr310 : (603417 / 100 : ℝ) ≤ (4000000000000 : ℝ) ^ (3 / 10 : ℝ) := by
    rw [← Real.rpow_le_rpow_iff (by norm_num) (by positivity) (by norm_num : (0 : ℝ) < 10)]
    rw [← Real.rpow_mul (by norm_num), show (3 / 10 : ℝ) * 10 = (3 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  have hi16 : (4000000000000 : ℝ) ^ (-(1 / 6 : ℝ)) ≤ 100 / 12599 := by
    rw [Real.rpow_neg (by norm_num), inv_le_iff_one_le_mul₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hr16 (by norm_num : (0 : ℝ) ≤ (100 / 12599))
    linarith only [h1, show (100 / 12599 : ℝ) * (12599 / 100) = 1 by norm_num]
  have hi14 : (4000000000000 : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 100 / 141421 := by
    rw [Real.rpow_neg (by norm_num), inv_le_iff_one_le_mul₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hr14 (by norm_num : (0 : ℝ) ≤ (100 / 141421))
    linarith only [h1, show (100 / 141421 : ℝ) * (141421 / 100) = 1 by norm_num]
  have hi310 : Real.log (4000000000000 : ℝ) / (4000000000000 : ℝ) ^ (3 / 10 : ℝ) ≤ (29017350 / 1000000) * (100 / 603417) := by
    calc Real.log (4000000000000 : ℝ) / (4000000000000 : ℝ) ^ (3 / 10 : ℝ)
        ≤ (29017350 / 1000000) / (4000000000000 : ℝ) ^ (3 / 10 : ℝ) := by gcongr
      _ ≤ (29017350 / 1000000) / (603417 / 100) := by gcongr
      _ = (29017350 / 1000000) * (100 / 603417) := by ring
  have hi16l : Real.log (4000000000000 : ℝ) / (4000000000000 : ℝ) ^ (1 / 6 : ℝ) ≤ (29017350 / 1000000) * (100 / 12599) := by
    calc Real.log (4000000000000 : ℝ) / (4000000000000 : ℝ) ^ (1 / 6 : ℝ)
        ≤ (29017350 / 1000000) / (4000000000000 : ℝ) ^ (1 / 6 : ℝ) := by gcongr
      _ ≤ (29017350 / 1000000) / (12599 / 100) := by gcongr
      _ = (29017350 / 1000000) * (100 / 12599) := by ring
  have hisq : Real.log (4000000000000 : ℝ) / Real.sqrt (4000000000000 : ℝ) ≤ (29017350 / 1000000) / 2000000 := by
    calc Real.log (4000000000000 : ℝ) / Real.sqrt (4000000000000 : ℝ)
        ≤ (29017350 / 1000000) / Real.sqrt (4000000000000 : ℝ) := by gcongr
      _ ≤ (29017350 / 1000000) / 2000000 := by gcongr
  have hrec : (2000000 : ℝ) / (29017350 / 1000000) ≤ Real.sqrt (4000000000000 : ℝ) / Real.log (4000000000000 : ℝ) := by
    calc (2000000 : ℝ) / (29017350 / 1000000)
        ≤ Real.sqrt (4000000000000 : ℝ) / (29017350 / 1000000) := by gcongr
      _ ≤ Real.sqrt (4000000000000 : ℝ) / Real.log (4000000000000 : ℝ) := by gcongr
  have hcomb : (1386296 / 1000000 + 1.008) + 1.04 * (100 / 12599) + 1.4 * (100 / 141421) +
      2 * ((29017350 / 1000000) * (100 / 603417)) + 2 * ((29017350 / 1000000) * (100 / 12599)) +
      (29017350 / 1000000) / 2000000 ≤ (1 / 3360 - 1 / (3910 : ℝ)) * (2000000 / (29017350 / 1000000)) := by norm_num
  have hr1 : 0 ≤ (1 / 3360 - 1 / (3910 : ℝ)) := by norm_num
  have hr2 := mul_le_mul_of_nonneg_left hrec hr1
  linarith only [hlog4n, hi16, hi14, hi310, hi16l, hisq, hcomb, hr2]

private lemma slab_5 {n : ℕ} (hn : 8000000000000 ≤ n) :
    (n : ℝ) / ((3735 : ℝ) * Real.log (n : ℝ)) ≤
      (n : ℝ) / ((3360 : ℝ) * Real.log (n : ℝ)) -
        ((Real.log 4 + 1.008) * Real.sqrt (n : ℝ) +
         1.04 * (n : ℝ) ^ (1 / 3 : ℝ) +
         1.4 * (n : ℝ) ^ (1 / 4 : ℝ) +
         2 * (n : ℝ) ^ (1 / 5 : ℝ) * Real.log (n : ℝ) +
         2 * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ)) - Real.log (n : ℝ) := by
  refine slab_point_ok (lo := 8000000000000) (sd := 3735) (by decide) (by decide) hn ?_
  have hlog4 : Real.log (4 : ℝ) ≤ (logHi 4 : ℝ) / 1000000 := by
    simpa using (logLo_le_log_le_logHi (n := 4) (by norm_num)).2
  have hlog4n : Real.log (4 : ℝ) ≤ 1386296 / 1000000 := by
    have hk : logHi 4 ≤ 1386296 := by decide +kernel
    have hkR : (logHi 4 : ℝ) ≤ 1386296 := by exact_mod_cast hk
    linarith only [hlog4, hkR]
  have hloglo : Real.log (8000000000000 : ℝ) ≤ 29710498 / 1000000 := by
    have hb := (logLo_le_log_le_logHi (n := 8000000000000) (by norm_num)).2
    have hk : logHi 8000000000000 ≤ 29710498 := by decide +kernel
    have hkR : (logHi 8000000000000 : ℝ) ≤ 29710498 := by exact_mod_cast hk
    linarith only [hb, hkR]
  have hloglo_pos : 0 < Real.log (8000000000000 : ℝ) := Real.log_pos (by norm_num)
  have hsq : (2828427 : ℝ) ≤ Real.sqrt (8000000000000 : ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
  have hr16 : (14142 / 100 : ℝ) ≤ (8000000000000 : ℝ) ^ (1 / 6 : ℝ) := by
    rw [← Real.rpow_le_rpow_iff (by norm_num) (by positivity) (by norm_num : (0 : ℝ) < 6)]
    rw [← Real.rpow_mul (by norm_num), show (1 / 6 : ℝ) * 6 = (1 : ℝ) by norm_num, Real.rpow_one]
    norm_num
  have hr14 : (168179 / 100 : ℝ) ≤ (8000000000000 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_le_rpow_iff (by norm_num) (by positivity) (by norm_num : (0 : ℝ) < 4)]
    rw [← Real.rpow_mul (by norm_num), show (1 / 4 : ℝ) * 4 = (1 : ℝ) by norm_num, Real.rpow_one]
    norm_num
  have hr310 : (742894 / 100 : ℝ) ≤ (8000000000000 : ℝ) ^ (3 / 10 : ℝ) := by
    rw [← Real.rpow_le_rpow_iff (by norm_num) (by positivity) (by norm_num : (0 : ℝ) < 10)]
    rw [← Real.rpow_mul (by norm_num), show (3 / 10 : ℝ) * 10 = (3 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num
  have hi16 : (8000000000000 : ℝ) ^ (-(1 / 6 : ℝ)) ≤ 100 / 14142 := by
    rw [Real.rpow_neg (by norm_num), inv_le_iff_one_le_mul₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hr16 (by norm_num : (0 : ℝ) ≤ (100 / 14142))
    linarith only [h1, show (100 / 14142 : ℝ) * (14142 / 100) = 1 by norm_num]
  have hi14 : (8000000000000 : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 100 / 168179 := by
    rw [Real.rpow_neg (by norm_num), inv_le_iff_one_le_mul₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hr14 (by norm_num : (0 : ℝ) ≤ (100 / 168179))
    linarith only [h1, show (100 / 168179 : ℝ) * (168179 / 100) = 1 by norm_num]
  have hi310 : Real.log (8000000000000 : ℝ) / (8000000000000 : ℝ) ^ (3 / 10 : ℝ) ≤ (29710498 / 1000000) * (100 / 742894) := by
    calc Real.log (8000000000000 : ℝ) / (8000000000000 : ℝ) ^ (3 / 10 : ℝ)
        ≤ (29710498 / 1000000) / (8000000000000 : ℝ) ^ (3 / 10 : ℝ) := by gcongr
      _ ≤ (29710498 / 1000000) / (742894 / 100) := by gcongr
      _ = (29710498 / 1000000) * (100 / 742894) := by ring
  have hi16l : Real.log (8000000000000 : ℝ) / (8000000000000 : ℝ) ^ (1 / 6 : ℝ) ≤ (29710498 / 1000000) * (100 / 14142) := by
    calc Real.log (8000000000000 : ℝ) / (8000000000000 : ℝ) ^ (1 / 6 : ℝ)
        ≤ (29710498 / 1000000) / (8000000000000 : ℝ) ^ (1 / 6 : ℝ) := by gcongr
      _ ≤ (29710498 / 1000000) / (14142 / 100) := by gcongr
      _ = (29710498 / 1000000) * (100 / 14142) := by ring
  have hisq : Real.log (8000000000000 : ℝ) / Real.sqrt (8000000000000 : ℝ) ≤ (29710498 / 1000000) / 2828427 := by
    calc Real.log (8000000000000 : ℝ) / Real.sqrt (8000000000000 : ℝ)
        ≤ (29710498 / 1000000) / Real.sqrt (8000000000000 : ℝ) := by gcongr
      _ ≤ (29710498 / 1000000) / 2828427 := by gcongr
  have hrec : (2828427 : ℝ) / (29710498 / 1000000) ≤ Real.sqrt (8000000000000 : ℝ) / Real.log (8000000000000 : ℝ) := by
    calc (2828427 : ℝ) / (29710498 / 1000000)
        ≤ Real.sqrt (8000000000000 : ℝ) / (29710498 / 1000000) := by gcongr
      _ ≤ Real.sqrt (8000000000000 : ℝ) / Real.log (8000000000000 : ℝ) := by gcongr
  have hcomb : (1386296 / 1000000 + 1.008) + 1.04 * (100 / 14142) + 1.4 * (100 / 168179) +
      2 * ((29710498 / 1000000) * (100 / 742894)) + 2 * ((29710498 / 1000000) * (100 / 14142)) +
      (29710498 / 1000000) / 2828427 ≤ (1 / 3360 - 1 / (3735 : ℝ)) * (2828427 / (29710498 / 1000000)) := by norm_num
  have hr1 : 0 ≤ (1 / 3360 - 1 / (3735 : ℝ)) := by norm_num
  have hr2 := mul_le_mul_of_nonneg_left hrec hr1
  linarith only [hlog4n, hi16, hi14, hi310, hi16l, hisq, hcomb, hr2]


theorem slabDen_le_psi_budget {n : ℕ} (hn : 1000000000000 ≤ n) :
    (n : ℝ) / ((slabDen n : ℝ) * Real.log (n : ℝ)) ≤
      (n : ℝ) / ((3360 : ℝ) * Real.log (n : ℝ)) -
        ((Real.log 4 + 1.008) * Real.sqrt (n : ℝ) +
         1.04 * (n : ℝ) ^ (1 / 3 : ℝ) +
         1.4 * (n : ℝ) ^ (1 / 4 : ℝ) +
         2 * (n : ℝ) ^ (1 / 5 : ℝ) * Real.log (n : ℝ) +
         2 * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ)) - Real.log (n : ℝ) := by
  unfold slabDen
  by_cases h8 : 8000000000000 ≤ n
  · rw [if_pos h8]; exact slab_5 h8
  rw [if_neg h8]
  by_cases h4 : 4000000000000 ≤ n
  · rw [if_pos h4]; exact slab_4 h4
  rw [if_neg h4]
  by_cases h2 : 2000000000000 ≤ n
  · rw [if_pos h2]; exact slab_3 h2
  rw [if_neg h2]
  by_cases h15 : 1500000000000 ≤ n
  · rw [if_pos h15]; exact slab_2 h15
  rw [if_neg h15]
  by_cases h12 : 1200000000000 ≤ n
  · rw [if_pos h12]; exact slab_1 h12
  rw [if_neg h12]
  exact slab_0 hn

theorem high_theta {q a n : ℕ} (hm : Even4AP.Good q) (hc : a.Coprime q)
    (h : Even4AP.threshold q ≤ n) :
    |∑ x11 ∈ Finset.range (n + 1) with Nat.mod x11 q = Nat.mod a q ∧ Nat.Prime x11, Real.log (x11 : ℝ) -
        (n : ℝ) / (q.totient : ℝ)| ≤
      (n : ℝ) / ((3360 : ℝ) * Real.log (n : ℝ)) -
        (Real.log 4 * Real.sqrt (n : ℝ) + 2 * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ)) := by
  have hGRH : GRHHyp := fun N _ χ s hre hne => LFunction_ne_zero_of_half_lt_re N χ s hre hne
  have hb := Even4AP.good_mod_bounds hm
  have hx12 : 1000000000000 ≤ n := by
    have : 1000000000000 ≤ Even4AP.threshold q := by
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact this.trans h
  refine theta_of_psi_strong hGRH hx12 ?_
  by_cases htop : 110000000000000 ≤ n
  · exact tail_bound_of_grh hGRH hb.1 hb.2.1 hc htop
  · exact slab_bound_even hGRH hb.1 hb.2.1 hc hm h (by omega)

end Even4AP.AnalyticTail
end
