import Mathlib
import Conjectures.Cuts.Task526c9b49614d44d25300ea64.Analytic3

noncomputable section

namespace Conjectures.Cuts.Task526cAnalytic

open Real Complex Finset Filter Metric Set MeasureTheory ArithmeticFunction
open scoped BigOperators Topology Classical
open Conjectures.Goldbach.GmUnsmoothPsiApAux

private def slabsFor (d : ℕ) : List (ℕ × ℕ) :=
  if d = 64 then
    [(11900000000000, 12000000000000),
     (12000000000000, 12200000000000),
     (12200000000000, 12500000000000),
     (12500000000000, 14000000000000),
     (14000000000000, 18000000000000),
     (18000000000000, 26000000000000),
     (26000000000000, 45000000000000),
     (45000000000000, 110000000000000)]
  else if d = 32 then
    [(12100000000000, 12500000000000),
     (12500000000000, 14000000000000),
     (14000000000000, 18000000000000),
     (18000000000000, 26000000000000),
     (26000000000000, 45000000000000),
     (45000000000000, 110000000000000)]
  else if d = 16 then
    [(12200000000000, 12600000000000),
     (12600000000000, 14000000000000),
     (14000000000000, 18000000000000),
     (18000000000000, 26000000000000),
     (26000000000000, 45000000000000),
     (45000000000000, 110000000000000)]
  else if d = 8 then
    [(12600000000000, 13000000000000),
     (13000000000000, 14000000000000),
     (14000000000000, 18000000000000),
     (18000000000000, 26000000000000),
     (26000000000000, 45000000000000),
     (45000000000000, 110000000000000)]
  else if d = 4 then
    [(13600000000000, 14000000000000),
     (14000000000000, 16000000000000),
     (16000000000000, 18000000000000),
     (18000000000000, 26000000000000),
     (26000000000000, 45000000000000),
     (45000000000000, 110000000000000)]
  else []

def xCut (d : ℕ) : ℕ :=
  if d = 64 then 11900000000000
  else if d = 32 then 12100000000000
  else if d = 16 then 12200000000000
  else if d = 8 then 12600000000000
  else 13600000000000

private lemma checkAllSlabs_true :
    ∀ d ∈ [64, 32, 16, 8, 4], ∀ s ∈ slabsFor d, checkSlabD s.1 s.2 d = true := by decide +kernel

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

private lemma avgQ_le {d : ℕ} [NeZero d] (hd3 : 3 ≤ d) (hd100 : d ≤ 100)
    (hnum_nn : 0 ≤ ∑ f ∈ d.divisors,
      if 0 ≤ phiPrimComp f then phiPrimComp f * (logHi f : ℤ) else phiPrimComp f * (logLo f : ℤ)) :
    (∑ f ∈ d.divisors, (phiPrimInt f : ℝ) * Real.log (f : ℝ)) / (d.totient : ℝ) ≤ (avgQHi1e6 d : ℝ) / 10 ^ 6 := by
  set φ : ℝ := (d.totient : ℝ)
  set ph : ℕ := d.totient
  have hph2 : 2 ≤ ph := totient_ge_two_of_three_le hd3
  have hφ0 : 0 < φ := by dsimp [φ]; exact_mod_cast (by omega : 0 < ph)
  have hceil : ∀ a b : ℕ, 0 < b → (a : ℝ) / (b : ℝ) ≤ (ceilDiv a b : ℝ) := by
    intro a b hb
    rw [div_le_iff₀ (by exact_mod_cast hb)]
    have hlt := Nat.lt_div_mul_add (a := a + b - 1) hb
    have hle : a ≤ ceilDiv a b * b := by unfold ceilDiv; omega
    exact_mod_cast hle
  have hsum_le : ∑ f ∈ d.divisors, (phiPrimInt f : ℝ) * Real.log (f : ℝ) ≤
      ((∑ f ∈ d.divisors, if 0 ≤ phiPrimComp f then phiPrimComp f * (logHi f : ℤ) else phiPrimComp f * (logLo f : ℤ) : ℤ) : ℝ) / 1000000 := by
    rw [Int.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun f hf => ?_
    have hf1 : 1 ≤ f := Nat.pos_of_mem_divisors hf
    have hf100 : f ≤ 100 := (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hf)).trans (by omega)
    rw [(phiPrimComp_eq f hf1 hf100).symm]
    obtain ⟨hlo, hhi⟩ := logLo_le_log_le_logHi hf1
    split_ifs with hnn
    · push_cast
      have hnnR : (0 : ℝ) ≤ (phiPrimComp f : ℝ) := by exact_mod_cast hnn
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hhi hnnR
    · push_cast
      have hnpR : (phiPrimComp f : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hnn)
      rw [mul_div_assoc]; exact mul_le_mul_of_nonpos_left hlo hnpR
  set numZ : ℤ := ∑ f ∈ d.divisors, if 0 ≤ phiPrimComp f then phiPrimComp f * (logHi f : ℤ) else phiPrimComp f * (logLo f : ℤ)
  have htoNat : (numZ.toNat : ℝ) = (numZ : ℝ) := by
    have : (numZ.toNat : ℤ) = numZ := Int.toNat_of_nonneg hnum_nn
    exact_mod_cast this
  have hcd := hceil numZ.toNat ph (by omega)
  dsimp [avgQHi1e6]
  calc (∑ f ∈ d.divisors, (phiPrimInt f : ℝ) * Real.log (f : ℝ)) / φ
      ≤ ((numZ : ℝ) / 1000000) / φ := div_le_div_of_nonneg_right hsum_le hφ0.le
    _ = ((numZ.toNat : ℝ) / (ph : ℝ)) / 10 ^ 6 := by rw [htoNat]; dsimp [φ, ph]; ring
    _ ≤ (ceilDiv numZ.toNat ph : ℝ) / 10 ^ 6 := div_le_div_of_nonneg_right hcd (by norm_num)

set_option maxHeartbeats 800000 in
private lemma slab_region_bound (hGRH : GRHHyp) {d a n : ℕ}
    (hd2pow : d = 4 ∨ d = 8 ∨ d = 16 ∨ d = 32 ∨ d = 64)
    (ha : Nat.Coprime a d) (hn_lo : xCut d ≤ n) (hn_hi : n ≤ 110000000000000) :
    |psiAP (n : ℝ) d a - (n : ℝ) / (d.totient : ℝ)| ≤
      (n : ℝ) / ((3360 : ℝ) * Real.log (n : ℝ)) -
        ((Real.log 4 + 1.008) * Real.sqrt (n : ℝ) +
         1.04 * (n : ℝ) ^ (1 / 3 : ℝ) +
         1.4 * (n : ℝ) ^ (1 / 4 : ℝ) +
         2 * (n : ℝ) ^ (1 / 5 : ℝ) * Real.log (n : ℝ) +
         2 * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log (n : ℝ)) := by
  have hd3 : 3 ≤ d := by rcases hd2pow with rfl | rfl | rfl | rfl | rfl <;> omega
  have hd100 : d ≤ 100 := by rcases hd2pow with rfl | rfl | rfl | rfl | rfl <;> omega
  have : NeZero d := ⟨by omega⟩
  have hd_mem : d ∈ ([64, 32, 16, 8, 4] : List ℕ) := by
    rcases hd2pow with rfl | rfl | rfl | rfl | rfl <;> simp
  have hex_slab : ∃ s ∈ slabsFor d, s.1 ≤ n ∧ n ≤ s.2 ∧ 10000000000000 ≤ s.1 := by
    rcases hd2pow with rfl | rfl | rfl | rfl | rfl
    · refine if h1 : n ≤ 14000000000000 then ⟨(13600000000000, 14000000000000), by simp [slabsFor], by simpa [xCut] using hn_lo, h1, by norm_num⟩
        else if h1b : n ≤ 16000000000000 then ⟨(14000000000000, 16000000000000), by simp [slabsFor], by omega, h1b, by norm_num⟩
        else if h2 : n ≤ 18000000000000 then ⟨(16000000000000, 18000000000000), by simp [slabsFor], by omega, h2, by norm_num⟩
        else if h3 : n ≤ 26000000000000 then ⟨(18000000000000, 26000000000000), by simp [slabsFor], by omega, h3, by norm_num⟩
        else if h4 : n ≤ 45000000000000 then ⟨(26000000000000, 45000000000000), by simp [slabsFor], by omega, h4, by norm_num⟩
        else ⟨(45000000000000, 110000000000000), by simp [slabsFor], by omega, hn_hi, by norm_num⟩
    · refine if h1a : n ≤ 13000000000000 then ⟨(12600000000000, 13000000000000), by simp [slabsFor], by simpa [xCut] using hn_lo, h1a, by norm_num⟩
        else if h1 : n ≤ 14000000000000 then ⟨(13000000000000, 14000000000000), by simp [slabsFor], by omega, h1, by norm_num⟩
        else if h2 : n ≤ 18000000000000 then ⟨(14000000000000, 18000000000000), by simp [slabsFor], by omega, h2, by norm_num⟩
        else if h3 : n ≤ 26000000000000 then ⟨(18000000000000, 26000000000000), by simp [slabsFor], by omega, h3, by norm_num⟩
        else if h4 : n ≤ 45000000000000 then ⟨(26000000000000, 45000000000000), by simp [slabsFor], by omega, h4, by norm_num⟩
        else ⟨(45000000000000, 110000000000000), by simp [slabsFor], by omega, hn_hi, by norm_num⟩
    · refine if h1a : n ≤ 12600000000000 then ⟨(12200000000000, 12600000000000), by simp [slabsFor], by simpa [xCut] using hn_lo, h1a, by norm_num⟩
        else if h1 : n ≤ 14000000000000 then ⟨(12600000000000, 14000000000000), by simp [slabsFor], by omega, h1, by norm_num⟩
        else if h2 : n ≤ 18000000000000 then ⟨(14000000000000, 18000000000000), by simp [slabsFor], by omega, h2, by norm_num⟩
        else if h3 : n ≤ 26000000000000 then ⟨(18000000000000, 26000000000000), by simp [slabsFor], by omega, h3, by norm_num⟩
        else if h4 : n ≤ 45000000000000 then ⟨(26000000000000, 45000000000000), by simp [slabsFor], by omega, h4, by norm_num⟩
        else ⟨(45000000000000, 110000000000000), by simp [slabsFor], by omega, hn_hi, by norm_num⟩
    · refine if h1a : n ≤ 12500000000000 then ⟨(12100000000000, 12500000000000), by simp [slabsFor], by simpa [xCut] using hn_lo, h1a, by norm_num⟩
        else if h1 : n ≤ 14000000000000 then ⟨(12500000000000, 14000000000000), by simp [slabsFor], by omega, h1, by norm_num⟩
        else if h2 : n ≤ 18000000000000 then ⟨(14000000000000, 18000000000000), by simp [slabsFor], by omega, h2, by norm_num⟩
        else if h3 : n ≤ 26000000000000 then ⟨(18000000000000, 26000000000000), by simp [slabsFor], by omega, h3, by norm_num⟩
        else if h4 : n ≤ 45000000000000 then ⟨(26000000000000, 45000000000000), by simp [slabsFor], by omega, h4, by norm_num⟩
        else ⟨(45000000000000, 110000000000000), by simp [slabsFor], by omega, hn_hi, by norm_num⟩
    · refine if h0a : n ≤ 12000000000000 then ⟨(11900000000000, 12000000000000), by simp [slabsFor], by simpa [xCut] using hn_lo, h0a, by norm_num⟩
        else if h0b : n ≤ 12200000000000 then ⟨(12000000000000, 12200000000000), by simp [slabsFor], by omega, h0b, by norm_num⟩
        else if h0c : n ≤ 12500000000000 then ⟨(12200000000000, 12500000000000), by simp [slabsFor], by omega, h0c, by norm_num⟩
        else if h1 : n ≤ 14000000000000 then ⟨(12500000000000, 14000000000000), by simp [slabsFor], by omega, h1, by norm_num⟩
        else if h2 : n ≤ 18000000000000 then ⟨(14000000000000, 18000000000000), by simp [slabsFor], by omega, h2, by norm_num⟩
        else if h3 : n ≤ 26000000000000 then ⟨(18000000000000, 26000000000000), by simp [slabsFor], by omega, h3, by norm_num⟩
        else if h4 : n ≤ 45000000000000 then ⟨(26000000000000, 45000000000000), by simp [slabsFor], by omega, h4, by norm_num⟩
        else ⟨(45000000000000, 110000000000000), by simp [slabsFor], by omega, hn_hi, by norm_num⟩
  obtain ⟨⟨xl, xr⟩, hslab_mem, hxl_n, hn_xr, hxl13⟩ := hex_slab
  dsimp only at hxl_n hn_xr hxl13
  have hchk := checkAllSlabs_true d hd_mem (xl, xr) hslab_mem
  simp only [checkSlabD, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hnum_nn', hL_ok⟩, hZ_ok⟩, hs6_pos⟩, hs6_pow⟩, hs4_pos⟩, hs4_pow⟩, hs10_pos⟩, hs10_pow⟩, herr_ok⟩ := hchk
  have hph_eq : d.totient = d / 2 := pow2_totient_eq hd2pow
  have hnum_eq := pow2_divSum_eq hd2pow
  have hnum_nn : 0 ≤ ∑ f ∈ d.divisors,
      if 0 ≤ phiPrimComp f then phiPrimComp f * (logHi f : ℤ) else phiPrimComp f * (logLo f : ℤ) :=
    hnum_eq ▸ hnum_nn'
  have hpf2 : d.primeFactors.card ≤ 2 := pow2_primeFactors_card hd2pow
  rw [← hph_eq] at hL_ok hZ_ok herr_ok
  set x : ℝ := (n : ℝ)
  have hx13 : (10 ^ 13 : ℝ) ≤ x := by dsimp [x]; exact_mod_cast (show 10 ^ 13 ≤ n by omega)
  have hmain := psiAP_abs_le_of_all_hadamard hGRH hd3 hd2pow hd100 hpf2 ha hx13
  dsimp only at hmain
  set φ : ℝ := (d.totient : ℝ)
  set ph : ℕ := d.totient
  set c : ℕ := 4 * ph
  set δ : ℝ := 4 * φ / Real.sqrt x
  set L : ℝ := Real.log (2 / δ)
  set avgQ : ℝ := (∑ f ∈ d.divisors, (phiPrimInt f : ℝ) * Real.log (f : ℝ)) / φ
  set sx_lo : ℕ := Nat.sqrt xl
  set sx_hi : ℕ := isqrtHi xr
  have hph2 : 2 ≤ ph := totient_ge_two_of_three_le hd3
  have hφ0 : 0 < φ := by dsimp [φ]; exact_mod_cast (by omega : 0 < ph)
  have hxl0 : 0 < xl := by omega
  have hxr0 : 0 < xr := by omega
  have hxl_x : (xl : ℝ) ≤ x := by dsimp [x]; exact_mod_cast hxl_n
  have hx_xr : x ≤ (xr : ℝ) := by dsimp [x]; exact_mod_cast hn_xr
  have hsx_lo_pos : 0 < sx_lo := Nat.sqrt_pos.mpr hxl0
  have hsx_lo_le : (sx_lo : ℝ) ≤ Real.sqrt x :=
    (isqrt_le_sqrt xl).trans (Real.sqrt_le_sqrt hxl_x)
  have hsx_le_hi : Real.sqrt x ≤ (sx_hi : ℝ) :=
    (Real.sqrt_le_sqrt hx_xr).trans (sqrt_le_isqrtHi xr)
  have hsx_pos : 0 < Real.sqrt x := lt_of_lt_of_le (by exact_mod_cast hsx_lo_pos) hsx_lo_le
  have hsx_hi_pos : 0 < (sx_hi : ℝ) := lt_of_lt_of_le hsx_pos hsx_le_hi
  have hx_pos : 0 < x := by linarith
  have hceil : ∀ a b : ℕ, 0 < b → (a : ℝ) / (b : ℝ) ≤ (ceilDiv a b : ℝ) := by
    intro a b hb
    rw [div_le_iff₀ (by exact_mod_cast hb)]
    have hlt := Nat.lt_div_mul_add (a := a + b - 1) hb
    have hle : a ≤ ceilDiv a b * b := by unfold ceilDiv; omega
    exact_mod_cast hle
  have hQ_le := avgQ_le hd3 hd100 hnum_nn
  have hQ_nn : 0 ≤ avgQ := by
    dsimp [avgQ]
    rw [← (sum_log_conductor_eq (d := d)).1]
    exact div_nonneg (Finset.sum_nonneg fun χ _ => Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero)) hφ0.le
  set L_hi : ℕ := logHi (2 * sx_hi) - logLo c
  have hL_le : L ≤ (L_hi : ℝ) / 10 ^ 6 := by
    have h2δ : 2 / δ = 2 * Real.sqrt x / (c : ℝ) := by
      dsimp [δ, c, ph, φ]; push_cast; field_simp [hsx_pos.ne', hφ0.ne']
    have hle : 2 / δ ≤ ((2 * sx_hi : ℕ) : ℝ) / (c : ℝ) := by
      rw [h2δ]; push_cast; gcongr
    have hlog1 : L ≤ Real.log ((2 * sx_hi : ℕ) : ℝ) - Real.log (c : ℝ) := by
      have h2sx_ne : ((2 * sx_hi : ℕ) : ℝ) ≠ 0 := by push_cast; positivity
      have hc_ne : (c : ℝ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
      dsimp [L]
      calc Real.log (2 / δ) ≤ Real.log (((2 * sx_hi : ℕ) : ℝ) / (c : ℝ)) :=
            Real.log_le_log (by positivity) hle
        _ = Real.log ((2 * sx_hi : ℕ) : ℝ) - Real.log (c : ℝ) := Real.log_div h2sx_ne hc_ne
    have hsx_hi_1 : 1 ≤ sx_hi := by
      have h1 : (1 : ℝ) ≤ (sx_hi : ℝ) := by
        have hsq1 : (1 : ℝ) ≤ Real.sqrt (xr : ℝ) := Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 1 ≤ xr))
        exact hsq1.trans (sqrt_le_isqrtHi xr)
      exact_mod_cast h1
    have ha := (logLo_le_log_le_logHi (n := 2 * sx_hi) (by omega)).2
    have hb := (logLo_le_log_le_logHi (n := c) (by omega)).1
    have hsub : (L_hi : ℝ) = (logHi (2 * sx_hi) : ℝ) - (logLo c : ℝ) := by
      dsimp [L_hi]; rw [Nat.cast_sub hL_ok]
    rw [hsub]; linarith only [hlog1, ha, hb]
  have hP_le : primePoleSum d / φ ≤ 0 := by
    have hpp0 : primePoleSum d = 0 := by
      unfold primePoleSum
      refine Finset.sum_eq_zero fun p hp => ?_
      have hpd : p ∣ d := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hp).1
      have hpp : p.Prime := (Finset.mem_filter.mp hp).2
      have hp2 : p = 2 := by
        have hpow2 : p ∣ 2 ^ 6 := by
          rcases hd2pow with rfl | rfl | rfl | rfl | rfl <;> exact hpd.trans (by decide)
        exact ((Nat.Prime.dvd_iff_eq (by decide : Nat.Prime 2) hpp.ne_one).mp
          (hpp.dvd_of_dvd_pow hpow2)).symm
      subst hp2
      have hdivOut1 : divOut 2 7 d = 1 := by
        rcases hd2pow with rfl | rfl | rfl | rfl | rfl <;> decide
      simp [hdivOut1]
    rw [hpp0, zero_div]
  set Q_hi : ℕ := avgQHi1e6 d
  have hQ_eq : Q_hi = avgQHi1e6Fast d := by
    dsimp [Q_hi, avgQHi1e6, avgQHi1e6Fast]
    rw [show d.totient = d / 2 from pow2_totient_eq hd2pow, hnum_eq]
  rw [← hQ_eq] at hZ_ok herr_ok
  set t_quad : ℕ := ceilDiv (159156 * L_hi * L_hi + 318311 * Q_hi * L_hi) (10 ^ 12)
  set t_linQ : ℕ := ceilDiv (628000 * Q_hi) (10 ^ 6)
  set t_pole : ℕ := ceilDiv 6688676 ph
  set t_linL : ℕ := (486500 * L_hi) / (10 ^ 6)
  set Z_core_N : ℕ := t_quad + t_linQ + t_pole - t_linL - 728600
  have hpi_inv1 : 1 / Real.pi ≤ 318311 / 10 ^ 6 := by
    calc 1 / Real.pi ≤ 1 / 3.141592 := one_div_le_one_div_of_le (by norm_num) Real.pi_gt_d6.le
      _ ≤ 318311 / 10 ^ 6 := by norm_num
  have hpi_inv2 : 1 / (2 * Real.pi) ≤ 159156 / 10 ^ 6 := by
    calc 1 / (2 * Real.pi) ≤ 1 / (2 * 3.141592) := one_div_le_one_div_of_le (by norm_num) (by linarith [Real.pi_gt_d6])
      _ ≤ 159156 / 10 ^ 6 := by norm_num
  set Z_core_R : ℝ := (1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * avgQ * L - 0.4865 * L + 0.6280 * avgQ -
      0.7286 + 6.688676 / φ + primePoleSum d / φ
  have hL_ge2 : (2 : ℝ) ≤ L := by
    have h2δ_ge : (100 : ℝ) ≤ 2 / δ := by
      dsimp [δ]
      rw [le_div_iff₀ (by positivity)]
      have hφ100 : φ ≤ 100 := by dsimp [φ]; exact_mod_cast (Nat.totient_le d).trans (by omega)
      have hsx13 : (3000000 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by norm_num; linarith only [hx13])
      have h1 : 4 * φ / Real.sqrt x ≤ 400 / 3000000 := by
        calc 4 * φ / Real.sqrt x ≤ 400 / Real.sqrt x := by gcongr; linarith only [hφ100]
          _ ≤ 400 / 3000000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsx13
      linarith only [h1]
    have hlog100 : (2 : ℝ) ≤ Real.log 100 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have h2e : Real.exp 2 ≤ (3 : ℝ) ^ 2 := by
        rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 2
      linarith only [h2e]
    exact hlog100.trans (Real.log_le_log (by norm_num) h2δ_ge)
  have hZcore_le : Z_core_R ≤ (Z_core_N : ℝ) / 10 ^ 6 := by
    have hL_mono : (1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * avgQ * L - 0.4865 * L ≤
        (1 / (2 * Real.pi)) * ((L_hi : ℝ) / 10 ^ 6) ^ 2 + (1 / Real.pi) * avgQ * ((L_hi : ℝ) / 10 ^ 6) -
        0.4865 * ((L_hi : ℝ) / 10 ^ 6) := by
      have hdL : 0 ≤ (L_hi : ℝ) / 10 ^ 6 - L := by linarith
      have hslope : 0 ≤ (1 / (2 * Real.pi)) * ((L_hi : ℝ) / 10 ^ 6 + L) + (1 / Real.pi) * avgQ - 0.4865 := by
        have hinv_lo : 1 / (3.1416 : ℝ) ≤ 1 / Real.pi := one_div_le_one_div_of_le Real.pi_pos Real.pi_lt_d4.le
        have h1 : (1 / (2 * Real.pi)) * 4 ≤ (1 / (2 * Real.pi)) * ((L_hi : ℝ) / 10 ^ 6 + L) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h2 : (1 / (2 * Real.pi)) * 4 = 2 * (1 / Real.pi) := by ring
        have h3 : 0 ≤ (1 / Real.pi) * avgQ := by positivity
        linarith only [hinv_lo, h1, h2, h3]
      have hprod := mul_nonneg hslope hdL
      linarith only [hprod, show ((1 / (2 * Real.pi)) * ((L_hi : ℝ) / 10 ^ 6 + L) + (1 / Real.pi) * avgQ - 0.4865) *
          ((L_hi : ℝ) / 10 ^ 6 - L) =
          ((1 / (2 * Real.pi)) * ((L_hi : ℝ) / 10 ^ 6) ^ 2 + (1 / Real.pi) * avgQ * ((L_hi : ℝ) / 10 ^ 6) -
           0.4865 * ((L_hi : ℝ) / 10 ^ 6)) -
          ((1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * avgQ * L - 0.4865 * L) by ring]
    have hquad_le : (1 / (2 * Real.pi)) * ((L_hi : ℝ) / 10 ^ 6) ^ 2 + (1 / Real.pi) * avgQ * ((L_hi : ℝ) / 10 ^ 6) ≤
        (t_quad : ℝ) / 10 ^ 6 := by
      have h1 : (1 / (2 * Real.pi)) * ((L_hi : ℝ) / 10 ^ 6) ^ 2 ≤ (159156 / 10 ^ 6 : ℝ) * ((L_hi : ℝ) / 10 ^ 6) ^ 2 :=
        mul_le_mul_of_nonneg_right hpi_inv2 (by positivity)
      have h2 : (1 / Real.pi) * avgQ * ((L_hi : ℝ) / 10 ^ 6) ≤
          (318311 / 10 ^ 6 : ℝ) * ((Q_hi : ℝ) / 10 ^ 6) * ((L_hi : ℝ) / 10 ^ 6) := by
        have ha := mul_le_mul hpi_inv1 hQ_le hQ_nn (by norm_num)
        exact mul_le_mul_of_nonneg_right ha (by positivity)
      have hcd := hceil (159156 * L_hi * L_hi + 318311 * Q_hi * L_hi) (10 ^ 12) (by norm_num)
      push_cast at hcd
      have hcd1 : (159156 * (L_hi : ℝ) * (L_hi : ℝ) + 318311 * (Q_hi : ℝ) * (L_hi : ℝ)) / 10 ^ 12 ≤ (t_quad : ℝ) := by
        dsimp only [t_quad]; norm_num at hcd ⊢; exact hcd
      have heq : (159156 / 10 ^ 6 : ℝ) * ((L_hi : ℝ) / 10 ^ 6) ^ 2 +
          (318311 / 10 ^ 6 : ℝ) * ((Q_hi : ℝ) / 10 ^ 6) * ((L_hi : ℝ) / 10 ^ 6) =
          ((159156 * (L_hi : ℝ) * (L_hi : ℝ) + 318311 * (Q_hi : ℝ) * (L_hi : ℝ)) / 10 ^ 12) / 10 ^ 6 := by ring
      have hcd' : ((159156 * (L_hi : ℝ) * (L_hi : ℝ) + 318311 * (Q_hi : ℝ) * (L_hi : ℝ)) / 10 ^ 12) / 10 ^ 6 ≤
          (t_quad : ℝ) / 10 ^ 6 := div_le_div_of_nonneg_right hcd1 (by norm_num)
      linarith only [h1, h2, heq, hcd']
    have hlinQ_le : 0.6280 * avgQ ≤ (t_linQ : ℝ) / 10 ^ 6 := by
      have h1 : 0.6280 * avgQ ≤ 0.6280 * ((Q_hi : ℝ) / 10 ^ 6) := mul_le_mul_of_nonneg_left hQ_le (by norm_num)
      have hcd := hceil (628000 * Q_hi) (10 ^ 6) (by norm_num)
      push_cast at hcd
      have hcd1 : (628000 * (Q_hi : ℝ)) / 10 ^ 6 ≤ (t_linQ : ℝ) := by
        dsimp only [t_linQ]; norm_num at hcd ⊢; exact hcd
      have hcd' : ((628000 * (Q_hi : ℝ)) / 10 ^ 6) / 10 ^ 6 ≤ (t_linQ : ℝ) / 10 ^ 6 :=
        div_le_div_of_nonneg_right hcd1 (by norm_num)
      linarith only [h1, hcd', show 0.6280 * ((Q_hi : ℝ) / 10 ^ 6) = ((628000 * (Q_hi : ℝ)) / 10 ^ 6) / 10 ^ 6 by ring]
    have hpole_le : 6.688676 / φ ≤ (t_pole : ℝ) / 10 ^ 6 := by
      have hcd := hceil 6688676 ph (by omega)
      have hcd' : ((6688676 : ℝ) / (ph : ℝ)) / 10 ^ 6 ≤ (t_pole : ℝ) / 10 ^ 6 :=
        div_le_div_of_nonneg_right hcd (by norm_num)
      have : 6.688676 / φ = ((6688676 : ℝ) / (ph : ℝ)) / 10 ^ 6 := by dsimp [φ, ph]; ring
      linarith only [hcd', this]
    have hlinL_ge : (t_linL : ℝ) / 10 ^ 6 ≤ 0.4865 * ((L_hi : ℝ) / 10 ^ 6) := by
      have hdm : ((t_linL : ℝ) * (10 ^ 6 : ℝ)) ≤ (486500 * L_hi : ℕ) := by
        exact_mod_cast Nat.div_mul_le_self (486500 * L_hi) (10 ^ 6)
      push_cast at hdm; linarith only [hdm]
    have hZN_cast : (Z_core_N : ℝ) = (t_quad : ℝ) + (t_linQ : ℝ) + (t_pole : ℝ) - (t_linL : ℝ) - 728600 := by
      dsimp [Z_core_N]
      have h1 : t_linL ≤ t_quad + t_linQ + t_pole := by omega
      have h2 : 728600 ≤ t_quad + t_linQ + t_pole - t_linL := by omega
      rw [Nat.cast_sub h2, Nat.cast_sub h1]; push_cast; ring
    rw [hZN_cast]
    dsimp [Z_core_R]
    linarith only [hL_mono, hquad_le, hlinQ_le, hpole_le, hP_le, hlinL_ge]
  have hδ_hi : δ ≤ (c : ℝ) / (sx_lo : ℝ) := by
    dsimp [δ, c, ph, φ]; push_cast
    exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hsx_lo_pos) hsx_lo_le
  have hZtot_le : (1 + 0.55 * δ) * Z_core_R ≤ ((Z_core_N + ceilDiv (55 * c * Z_core_N) (100 * sx_lo) : ℕ) : ℝ) / 10 ^ 6 := by
    have h1 : (1 + 0.55 * δ) * Z_core_R ≤ (1 + 0.55 * ((c : ℝ) / (sx_lo : ℝ))) * ((Z_core_N : ℝ) / 10 ^ 6) := by
      have hfa : 1 + 0.55 * δ ≤ 1 + 0.55 * ((c : ℝ) / (sx_lo : ℝ)) := by linarith only [hδ_hi]
      have hzn : 0 ≤ (Z_core_N : ℝ) / 10 ^ 6 := by positivity
      calc (1 + 0.55 * δ) * Z_core_R ≤ (1 + 0.55 * δ) * ((Z_core_N : ℝ) / 10 ^ 6) :=
            mul_le_mul_of_nonneg_left hZcore_le (by positivity)
        _ ≤ (1 + 0.55 * ((c : ℝ) / (sx_lo : ℝ))) * ((Z_core_N : ℝ) / 10 ^ 6) :=
            mul_le_mul_of_nonneg_right hfa hzn
    have hcd := hceil (55 * c * Z_core_N) (100 * sx_lo) (by positivity)
    push_cast at hcd ⊢
    have hcd' : ((55 * (c : ℝ) * (Z_core_N : ℝ)) / (100 * (sx_lo : ℝ))) / 10 ^ 6 ≤
        (ceilDiv (55 * c * Z_core_N) (100 * sx_lo) : ℝ) / 10 ^ 6 := div_le_div_of_nonneg_right hcd (by norm_num)
    linarith only [h1, hcd', show (1 + 0.55 * ((c : ℝ) / (sx_lo : ℝ))) * ((Z_core_N : ℝ) / 10 ^ 6) =
        (Z_core_N : ℝ) / 10 ^ 6 + ((55 * (c : ℝ) * (Z_core_N : ℝ)) / (100 * (sx_lo : ℝ))) / 10 ^ 6 by ring]
  have hextra_le : (50.15 + 7 * Real.log x) / Real.sqrt x ≤ (ceilDiv (50150000 + 7 * logHi xr) sx_lo : ℝ) / 10 ^ 6 := by
    have hlogx : Real.log x ≤ (logHi xr : ℝ) / 10 ^ 6 := by
      have h1 : Real.log x ≤ Real.log (xr : ℝ) := Real.log_le_log hx_pos hx_xr
      have h2 := (logLo_le_log_le_logHi (n := xr) (by omega)).2
      linarith only [h1, h2]
    have h1 : (50.15 + 7 * Real.log x) / Real.sqrt x ≤ (50.15 + 7 * ((logHi xr : ℝ) / 10 ^ 6)) / (sx_lo : ℝ) := by
      calc (50.15 + 7 * Real.log x) / Real.sqrt x
          ≤ (50.15 + 7 * ((logHi xr : ℝ) / 10 ^ 6)) / Real.sqrt x := by gcongr
        _ ≤ (50.15 + 7 * ((logHi xr : ℝ) / 10 ^ 6)) / (sx_lo : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hsx_lo_pos) hsx_lo_le
    have hcd := hceil (50150000 + 7 * logHi xr) sx_lo hsx_lo_pos
    push_cast at hcd
    have hcd' : ((50150000 + 7 * (logHi xr : ℝ)) / (sx_lo : ℝ)) / 10 ^ 6 ≤
        (ceilDiv (50150000 + 7 * logHi xr) sx_lo : ℝ) / 10 ^ 6 := div_le_div_of_nonneg_right hcd (by norm_num)
    linarith only [h1, hcd', show (50.15 + 7 * ((logHi xr : ℝ) / 10 ^ 6)) / (sx_lo : ℝ) =
        ((50150000 + 7 * (logHi xr : ℝ)) / (sx_lo : ℝ)) / 10 ^ 6 by ring]
  have hsmooth_le : 4 * (1 + 1.2 * δ) ≤ ((4000000 + ceilDiv (4800000 * c) sx_lo : ℕ) : ℝ) / 10 ^ 6 := by
    have h1 : 4 * (1 + 1.2 * δ) ≤ 4 + 4.8 * ((c : ℝ) / (sx_lo : ℝ)) := by linarith only [hδ_hi]
    have hcd := hceil (4800000 * c) sx_lo hsx_lo_pos
    push_cast at hcd ⊢
    have hcd' : ((4800000 * (c : ℝ)) / (sx_lo : ℝ)) / 10 ^ 6 ≤
        (ceilDiv (4800000 * c) sx_lo : ℝ) / 10 ^ 6 := div_le_div_of_nonneg_right hcd (by norm_num)
    linarith only [h1, hcd', show 4 + 4.8 * ((c : ℝ) / (sx_lo : ℝ)) =
        (4000000 : ℝ) / 10 ^ 6 + ((4800000 * (c : ℝ)) / (sx_lo : ℝ)) / 10 ^ 6 by ring]
  set s6 : ℕ := sixthLo xl
  set s4 : ℕ := Nat.sqrt sx_lo
  set s10 : ℕ := tenthCubeLo xl
  set theta_sub : ℕ := 2394296 + ceilDiv (2 * logHi xr + 1040000) s6 + ceilDiv 1400000 s4 + ceilDiv (2 * logHi xr) s10
  have hlogx : Real.log x ≤ (logHi xr : ℝ) / 10 ^ 6 :=
    (Real.log_le_log hx_pos hx_xr).trans
      (by simpa [show (10 ^ 6 : ℝ) = 1000000 by norm_num] using (logLo_le_log_le_logHi (n := xr) (by omega)).2)
  have htheta_sub_le :
      ((Real.log 4 + 1.008) * Real.sqrt x + 1.04 * x ^ (1 / 3 : ℝ) +
       1.4 * x ^ (1 / 4 : ℝ) + 2 * x ^ (1 / 5 : ℝ) * Real.log x +
       2 * x ^ (1 / 3 : ℝ) * Real.log x) / Real.sqrt x ≤ (theta_sub : ℝ) / 10 ^ 6 := by
    have hs6_r : (s6 : ℝ) ≤ x ^ (1 / 6 : ℝ) := by
      have h1 : ((s6 : ℝ) ^ (6 : ℝ)) ≤ x := by
        rw [show (6 : ℝ) = (6 : ℕ) by norm_num, Real.rpow_natCast]
        exact (by exact_mod_cast hs6_pow : (s6 : ℝ) ^ 6 ≤ (xl : ℝ)).trans hxl_x
      calc (s6 : ℝ) = ((s6 : ℝ) ^ (6 : ℝ)) ^ (1 / 6 : ℝ) := by
            rw [← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
        _ ≤ x ^ (1 / 6 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have hs4_r : (s4 : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
      have h1 : ((s4 : ℝ) ^ (4 : ℝ)) ≤ x := by
        rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
        exact (by exact_mod_cast hs4_pow : (s4 : ℝ) ^ 4 ≤ (xl : ℝ)).trans hxl_x
      calc (s4 : ℝ) = ((s4 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
        _ ≤ x ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have hs10_r : (s10 : ℝ) ≤ x ^ (3 / 10 : ℝ) := by
      have h1 : ((s10 : ℝ) ^ (10 : ℝ)) ≤ x ^ (3 : ℝ) := by
        rw [show (10 : ℝ) = (10 : ℕ) by norm_num, Real.rpow_natCast, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
        have hxl3 : (xl : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by positivity) hxl_x 3
        exact (by exact_mod_cast hs10_pow : (s10 : ℝ) ^ 10 ≤ (xl : ℝ) ^ 3).trans hxl3
      calc (s10 : ℝ) = ((s10 : ℝ) ^ (10 : ℝ)) ^ (1 / 10 : ℝ) := by
            rw [← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
        _ ≤ (x ^ (3 : ℝ)) ^ (1 / 10 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
        _ = x ^ (3 / 10 : ℝ) := by rw [← Real.rpow_mul hx_pos.le]; norm_num
    have hx6_eq : x ^ (1 / 3 : ℝ) / Real.sqrt x = 1 / x ^ (1 / 6 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hx_pos,
        show (1 : ℝ) / x ^ (1 / 6 : ℝ) = x ^ (-(1 / 6 : ℝ)) by rw [one_div, ← Real.rpow_neg hx_pos.le]]
      congr 1; norm_num
    have hx4_eq : x ^ (1 / 4 : ℝ) / Real.sqrt x = 1 / x ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hx_pos,
        show (1 : ℝ) / x ^ (1 / 4 : ℝ) = x ^ (-(1 / 4 : ℝ)) by rw [one_div, ← Real.rpow_neg hx_pos.le]]
      congr 1; norm_num
    have hx10_eq : x ^ (1 / 5 : ℝ) / Real.sqrt x = 1 / x ^ (3 / 10 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hx_pos,
        show (1 : ℝ) / x ^ (3 / 10 : ℝ) = x ^ (-(3 / 10 : ℝ)) by rw [one_div, ← Real.rpow_neg hx_pos.le]]
      congr 1; norm_num
    have hlog4 : Real.log 4 + 1.008 ≤ 2394296 / 10 ^ 6 := by
      have ha := (logLo_le_log_le_logHi (n := 4) (by norm_num)).2
      have hd : logHi 4 ≤ 1386296 := by decide +kernel
      have hdR : (logHi 4 : ℝ) / 1000000 ≤ 1386296 / 1000000 := by
        have h' : (logHi 4 : ℝ) ≤ 1386296 := by exact_mod_cast hd
        linarith only [h']
      push_cast at ha
      norm_num at ha ⊢; linarith only [ha, hdR]
    have hc6 := hceil (2 * logHi xr + 1040000) s6 hs6_pos
    have hc4 := hceil 1400000 s4 hs4_pos
    have hc10 := hceil (2 * logHi xr) s10 hs10_pos
    have ht1 : (1.04 * x ^ (1 / 3 : ℝ) + 2 * x ^ (1 / 3 : ℝ) * Real.log x) / Real.sqrt x ≤
        (ceilDiv (2 * logHi xr + 1040000) s6 : ℝ) / 10 ^ 6 := by
      have hrew : (1.04 * x ^ (1 / 3 : ℝ) + 2 * x ^ (1 / 3 : ℝ) * Real.log x) / Real.sqrt x =
          (1.04 + 2 * Real.log x) / x ^ (1 / 6 : ℝ) := by
        calc _ = (1.04 + 2 * Real.log x) * (x ^ (1 / 3 : ℝ) / Real.sqrt x) := by ring
          _ = (1.04 + 2 * Real.log x) * (1 / x ^ (1 / 6 : ℝ)) := by rw [hx6_eq]
          _ = _ := by ring
      rw [hrew]
      have hnum : 1.04 + 2 * Real.log x ≤ ((2 * logHi xr + 1040000 : ℕ) : ℝ) / 10 ^ 6 := by
        push_cast; linarith only [hlogx]
      have hs6_r_pos : (0 : ℝ) < (s6 : ℝ) := by exact_mod_cast hs6_pos
      have hd1 : (1.04 + 2 * Real.log x) / x ^ (1 / 6 : ℝ) ≤ (((2 * logHi xr + 1040000 : ℕ) : ℝ) / 10 ^ 6) / (s6 : ℝ) :=
        div_le_div₀ (by positivity) hnum hs6_r_pos hs6_r
      have hd2 : (((2 * logHi xr + 1040000 : ℕ) : ℝ) / (s6 : ℝ)) / 10 ^ 6 ≤
          (ceilDiv (2 * logHi xr + 1040000) s6 : ℝ) / 10 ^ 6 := div_le_div_of_nonneg_right hc6 (by norm_num)
      linarith only [hd1, hd2, show (((2 * logHi xr + 1040000 : ℕ) : ℝ) / 10 ^ 6) / (s6 : ℝ) =
        (((2 * logHi xr + 1040000 : ℕ) : ℝ) / (s6 : ℝ)) / 10 ^ 6 by ring]
    have ht2 : (1.4 * x ^ (1 / 4 : ℝ)) / Real.sqrt x ≤ (ceilDiv 1400000 s4 : ℝ) / 10 ^ 6 := by
      have hrew : (1.4 * x ^ (1 / 4 : ℝ)) / Real.sqrt x = 1.4 / x ^ (1 / 4 : ℝ) := by
        calc _ = 1.4 * (x ^ (1 / 4 : ℝ) / Real.sqrt x) := by ring
          _ = 1.4 * (1 / x ^ (1 / 4 : ℝ)) := by rw [hx4_eq]
          _ = _ := by ring
      rw [hrew]
      have hs4_r_pos : (0 : ℝ) < (s4 : ℝ) := by exact_mod_cast hs4_pos
      have hd1 : 1.4 / x ^ (1 / 4 : ℝ) ≤ 1.4 / (s4 : ℝ) := div_le_div_of_nonneg_left (by norm_num) hs4_r_pos hs4_r
      have hd2 : ((1400000 : ℝ) / (s4 : ℝ)) / 10 ^ 6 ≤ (ceilDiv 1400000 s4 : ℝ) / 10 ^ 6 :=
        div_le_div_of_nonneg_right (by simpa using hc4) (by norm_num)
      linarith only [hd1, hd2, show 1.4 / (s4 : ℝ) = ((1400000 : ℝ) / (s4 : ℝ)) / 10 ^ 6 by ring]
    have ht3 : (2 * x ^ (1 / 5 : ℝ) * Real.log x) / Real.sqrt x ≤ (ceilDiv (2 * logHi xr) s10 : ℝ) / 10 ^ 6 := by
      have hrew : (2 * x ^ (1 / 5 : ℝ) * Real.log x) / Real.sqrt x = (2 * Real.log x) / x ^ (3 / 10 : ℝ) := by
        calc _ = (2 * Real.log x) * (x ^ (1 / 5 : ℝ) / Real.sqrt x) := by ring
          _ = (2 * Real.log x) * (1 / x ^ (3 / 10 : ℝ)) := by rw [hx10_eq]
          _ = _ := by ring
      rw [hrew]
      have hs10_r_pos : (0 : ℝ) < (s10 : ℝ) := by exact_mod_cast hs10_pos
      have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith only [hx13])
      have hnum : 2 * Real.log x ≤ ((2 * logHi xr : ℕ) : ℝ) / 10 ^ 6 := by push_cast; linarith only [hlogx]
      have hd1 : (2 * Real.log x) / x ^ (3 / 10 : ℝ) ≤ (((2 * logHi xr : ℕ) : ℝ) / 10 ^ 6) / (s10 : ℝ) :=
        div_le_div₀ (by positivity) hnum hs10_r_pos hs10_r
      have hd2 : (((2 * logHi xr : ℕ) : ℝ) / (s10 : ℝ)) / 10 ^ 6 ≤
          (ceilDiv (2 * logHi xr) s10 : ℝ) / 10 ^ 6 := div_le_div_of_nonneg_right hc10 (by norm_num)
      linarith only [hd1, hd2, show (((2 * logHi xr : ℕ) : ℝ) / 10 ^ 6) / (s10 : ℝ) =
        (((2 * logHi xr : ℕ) : ℝ) / (s10 : ℝ)) / 10 ^ 6 by ring]
    dsimp [theta_sub]
    push_cast
    have hsplit_div :
        ((Real.log 4 + 1.008) * Real.sqrt x + 1.04 * x ^ (1 / 3 : ℝ) +
         1.4 * x ^ (1 / 4 : ℝ) + 2 * x ^ (1 / 5 : ℝ) * Real.log x +
         2 * x ^ (1 / 3 : ℝ) * Real.log x) / Real.sqrt x =
        (Real.log 4 + 1.008) +
        (1.04 * x ^ (1 / 3 : ℝ) + 2 * x ^ (1 / 3 : ℝ) * Real.log x) / Real.sqrt x +
        (1.4 * x ^ (1 / 4 : ℝ)) / Real.sqrt x +
        (2 * x ^ (1 / 5 : ℝ) * Real.log x) / Real.sqrt x := by
      rw [add_div, add_div, add_div, add_div, mul_div_cancel_right₀ _ hsx_pos.ne']; ring
    rw [hsplit_div]
    linarith only [hlog4, ht1, ht2, ht3]
  have htarget_le : (((sx_lo * 10 ^ 12) / (3360 * logHi xl) : ℕ) : ℝ) / 10 ^ 6 ≤ Real.sqrt x / (3360 * Real.log x) := by
    have hlogxl_hi := (logLo_le_log_le_logHi (n := xl) (by omega)).2
    have hlogxl_pos : 0 < Real.log (xl : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < xl))
    have hlogxl_2 : (2 : ℝ) ≤ Real.log (xl : ℝ) := by
      have : (100 : ℝ) ≤ (xl : ℝ) := by exact_mod_cast (by omega : 100 ≤ xl)
      have h100 : (2 : ℝ) ≤ Real.log 100 := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        have : Real.exp 2 ≤ (3 : ℝ) ^ 2 := by
          rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
          exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 2
        linarith
      exact h100.trans (Real.log_le_log (by norm_num) this)
    have hanti : Real.log x / Real.sqrt x ≤ Real.log (xl : ℝ) / Real.sqrt (xl : ℝ) := by
      simpa only [pow_one] using log_pow_div_sqrt_antitone (k := 1) le_rfl (by exact_mod_cast hxl0)
        (by norm_num; exact hlogxl_2) hxl_x
    have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le hlogxl_pos (Real.log_le_log (by exact_mod_cast hxl0) hxl_x)
    have hrec : Real.sqrt (xl : ℝ) / Real.log (xl : ℝ) ≤ Real.sqrt x / Real.log x := by
      rw [div_le_div_iff₀ hlogxl_pos hlogx_pos]
      have h1 := (div_le_div_iff₀ hsx_pos (Real.sqrt_pos.mpr (by exact_mod_cast hxl0))).mp hanti
      linarith only [h1]
    have hdm : (((sx_lo * 10 ^ 12) / (3360 * logHi xl) : ℕ) : ℝ) * ((3360 * logHi xl : ℕ) : ℝ) ≤ ((sx_lo * 10 ^ 12 : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (sx_lo * 10 ^ 12) (3360 * logHi xl)
    have hlogHi_pos : 0 < (logHi xl : ℝ) := by
      have h1 : (0 : ℝ) < (logHi xl : ℝ) / 1000000 := lt_of_lt_of_le hlogxl_pos hlogxl_hi
      linarith only [h1]
    have hstep1 : (((sx_lo * 10 ^ 12) / (3360 * logHi xl) : ℕ) : ℝ) / 10 ^ 6 ≤ (sx_lo : ℝ) / (3360 * ((logHi xl : ℝ) / 10 ^ 6)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      push_cast at hdm; linarith only [hdm]
    have hstep2 : (sx_lo : ℝ) / (3360 * ((logHi xl : ℝ) / 10 ^ 6)) ≤ Real.sqrt (xl : ℝ) / (3360 * Real.log (xl : ℝ)) := by
      calc (sx_lo : ℝ) / (3360 * ((logHi xl : ℝ) / 10 ^ 6))
          ≤ Real.sqrt (xl : ℝ) / (3360 * ((logHi xl : ℝ) / 10 ^ 6)) :=
            div_le_div_of_nonneg_right (isqrt_le_sqrt xl) (by positivity)
        _ ≤ Real.sqrt (xl : ℝ) / (3360 * Real.log (xl : ℝ)) :=
            div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) (by linarith only [hlogxl_hi])
    have hstep3 : Real.sqrt (xl : ℝ) / (3360 * Real.log (xl : ℝ)) ≤ Real.sqrt x / (3360 * Real.log x) := by
      rw [mul_comm 3360 (Real.log (xl : ℝ)), mul_comm 3360 (Real.log x), ← div_div, ← div_div]
      exact div_le_div_of_nonneg_right hrec (by norm_num)
    exact hstep1.trans (hstep2.trans hstep3)
  have herr_R :
      ((Z_core_N + ceilDiv (55 * c * Z_core_N) (100 * sx_lo) : ℕ) : ℝ) / 10 ^ 6 +
      (ceilDiv (50150000 + 7 * logHi xr) sx_lo : ℝ) / 10 ^ 6 +
      ((4000000 + ceilDiv (4800000 * c) sx_lo : ℕ) : ℝ) / 10 ^ 6 +
      (theta_sub : ℝ) / 10 ^ 6 ≤
      (((sx_lo * 10 ^ 12) / (3360 * logHi xl) : ℕ) : ℝ) / 10 ^ 6 := by
    have herr_nat : (Z_core_N + ceilDiv (55 * c * Z_core_N) (100 * sx_lo) +
        ceilDiv (50150000 + 7 * logHi xr) sx_lo + (4000000 + ceilDiv (4800000 * c) sx_lo) + theta_sub : ℝ) ≤
        (((sx_lo * 10 ^ 12) / (3360 * logHi xl) : ℕ) : ℝ) := by exact_mod_cast herr_ok
    push_cast at herr_nat ⊢
    linarith only [herr_nat]
  have hcomb_err :
      (1 + 0.55 * δ) * Z_core_R + (50.15 + 7 * Real.log x) / Real.sqrt x + 4 * (1 + 1.2 * δ) +
      ((Real.log 4 + 1.008) * Real.sqrt x + 1.04 * x ^ (1 / 3 : ℝ) + 1.4 * x ^ (1 / 4 : ℝ) +
       2 * x ^ (1 / 5 : ℝ) * Real.log x + 2 * x ^ (1 / 3 : ℝ) * Real.log x) / Real.sqrt x ≤
      Real.sqrt x / (3360 * Real.log x) := by
    linarith only [hZtot_le, hextra_le, hsmooth_le, htheta_sub_le, herr_R, htarget_le]
  have hfinal := mul_le_mul_of_nonneg_left hcomb_err hsx_pos.le
  have hsq_eq : Real.sqrt x * (Real.sqrt x / (3360 * Real.log x)) = x / (3360 * Real.log x) := by
    rw [mul_div_assoc', Real.mul_self_sqrt (by positivity)]
  have hmul_sub :
      Real.sqrt x * (((Real.log 4 + 1.008) * Real.sqrt x + 1.04 * x ^ (1 / 3 : ℝ) +
       1.4 * x ^ (1 / 4 : ℝ) + 2 * x ^ (1 / 5 : ℝ) * Real.log x +
       2 * x ^ (1 / 3 : ℝ) * Real.log x) / Real.sqrt x) =
      (Real.log 4 + 1.008) * Real.sqrt x + 1.04 * x ^ (1 / 3 : ℝ) +
       1.4 * x ^ (1 / 4 : ℝ) + 2 * x ^ (1 / 5 : ℝ) * Real.log x +
       2 * x ^ (1 / 3 : ℝ) * Real.log x := by
    exact mul_div_cancel₀ _ hsx_pos.ne'
  rw [mul_add, hsq_eq, hmul_sub] at hfinal
  linarith only [hmain, hfinal]

private lemma tail_bound_of_grh (hGRH : GRHHyp) {d a n : ℕ}
    (hd3 : 3 ≤ d) (hd99 : d ≤ 99) (ha : Nat.Coprime a d) (hn : 110000000000000 ≤ n) :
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
  have hlogd_hi : Real.log (d : ℝ) ≤ (4.596 : ℝ) := by
    have h1 : Real.log (d : ℝ) ≤ Real.log (99 : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < d)) (by exact_mod_cast hd99)
    have h2 := (logLo_le_log_le_logHi (n := 99) (by norm_num)).2
    have h3 : logHi 99 ≤ 4595128 := by decide +kernel
    have h3R : (logHi 99 : ℝ) ≤ 4595128 := by exact_mod_cast h3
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
      4.596 * (32.332 ^ 2 / 10488088) / (2 * 3.1415) := by
    have hnum : Real.log (d : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) ≤ 4.596 * (32.332 ^ 2 / 10488088) :=
      mul_le_mul hlogd_hi (hanti2.trans hq2) (by positivity) (by norm_num)
    calc Real.log (d : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) / (2 * Real.pi)
        ≤ (4.596 * (32.332 ^ 2 / 10488088)) / (2 * Real.pi) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ (4.596 * (32.332 ^ 2 / 10488088)) / (2 * 3.1415) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [hpi_lo])
  have ht3 : (3 / 4 : ℝ) * ((Real.log x) ^ 2 / Real.sqrt x) ≤ (3 / 4 : ℝ) * (32.332 ^ 2 / 10488088) :=
    mul_le_mul_of_nonneg_left (hanti2.trans hq2) (by norm_num)
  have ht4 : (1 / 2 : ℝ) * Real.log (d : ℝ) * (Real.log x / Real.sqrt x) ≤
      (1 / 2 : ℝ) * 4.596 * (32.332 / 10488088) := by
    have h1 : (1 / 2 : ℝ) * Real.log (d : ℝ) ≤ (1 / 2 : ℝ) * 4.596 := by linarith only [hlogd_hi]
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
    log_div_rpow_antitone (by norm_num) hx0_pos (by linarith only [hlogx0_lo]) hx0_le
  have hanti_310 : Real.log x / x ^ (3 / 10 : ℝ) ≤ Real.log x0 / x0 ^ (3 / 10 : ℝ) :=
    log_div_rpow_antitone (by norm_num) hx0_pos (by linarith only [hlogx0_lo]) hx0_le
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

lemma sum_range_modEq_eq_psiAP (n d a : ℕ) :
    (∑ k ∈ (Finset.range (n + 1)).filter (fun k => k % d = a % d),
      ArithmeticFunction.vonMangoldt k) = psiAP (n : ℝ) d a := by
  unfold psiAP
  rw [Nat.floor_natCast]
  have hfilt : (Finset.Icc 1 n).filter (fun k => Nat.ModEq d k a) =
      (Finset.Icc 1 n).filter (fun k => k % d = a % d) := rfl
  rw [hfilt]
  have hsub : (Finset.Icc 1 n).filter (fun k => k % d = a % d) ⊆
      (Finset.range (n + 1)).filter (fun k => k % d = a % d) := by
    intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hmem, hmod⟩
    rcases Finset.mem_Icc.mp hmem with ⟨_, hle⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hmod⟩
  symm
  refine Finset.sum_subset hsub ?_
  intro k hk hnot
  rcases Finset.mem_filter.mp hk with ⟨hmem, hmod⟩
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem)
  have hk0 : k = 0 := by
    by_contra hne
    have h1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hne
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, hle⟩, hmod⟩)
  subst hk0
  simp

theorem tail_bound (x1 x2 x3 : ℕ) (hd2pow : x1 = 4 ∨ x1 = 8 ∨ x1 = 16 ∨ x1 = 32 ∨ x1 = 64)
    (hcop : x2.Coprime x1) (hx : xCut x1 ≤ x3) :
    |∑ x11 ∈ Finset.range (x3 + (1 : ℕ)) with x11 % x1 = x2 % x1 ∧ Nat.Prime x11, Real.log (x11 : ℝ) -
      (x3 : ℝ) / (x1.totient : ℝ)| ≤
      (x3 : ℝ) / ((3360 : ℝ) * Real.log (x3 : ℝ)) -
        (Real.log (4 : ℝ) * √(x3 : ℝ) + (2 : ℝ) * (x3 : ℝ) ^ (1 / 3 : ℝ) * Real.log (x3 : ℝ)) := by
  have hGRH : GRHHyp := fun N _ χ s hre hne => LFunction_ne_zero_of_half_lt_re N χ s hre hne
  have hd3 : 3 ≤ x1 := by rcases hd2pow with rfl | rfl | rfl | rfl | rfl <;> omega
  have hd99 : x1 ≤ 99 := by rcases hd2pow with rfl | rfl | rfl | rfl | rfl <;> omega
  have hx12 : 1000000000000 ≤ x3 := by
    rcases hd2pow with rfl | rfl | rfl | rfl | rfl <;> simp [xCut] at hx <;> omega
  refine theta_of_psi_strong hGRH hx12 ?_
  by_cases htop : 110000000000000 ≤ x3
  · exact tail_bound_of_grh hGRH hd3 hd99 hcop htop
  · exact slab_region_bound hGRH hd2pow hcop hx (by omega)


end Conjectures.Cuts.Task526cAnalytic
end
