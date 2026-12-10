import Mathlib
import Conjectures.Goldbach.ZetaTruncatedExplicitPsi
import Conjectures.Goldbach.ZetaZeroCountExplicit
import Conjectures.Goldbach.Littlewood1914PsiOscillationSignChanges.ExplicitKernel

namespace Conjectures.Goldbach.Littlewood1914PsiOscillationSignChanges

open Complex Real Set Filter MeasureTheory ArithmeticFunction
open scoped BigOperators Topology Classical

/-! ### Section 6: Explicit formula for avgE(u, h) under RH -/

private lemma exp_quarter_sq_bound {u : ℝ} (hu : 0 ≤ u) :
    u ^ 2 / 16 ≤ Real.exp (u / 2) := by
  have h1 : u / 4 ≤ Real.exp (u / 4) := by linarith [Real.add_one_le_exp (u / 4)]
  have h2 : (u / 4) ^ 2 ≤ (Real.exp (u / 4)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) h1 2
  have he : (Real.exp (u / 4)) ^ 2 = Real.exp (u / 2) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [he] at h2
  linarith

private lemma avgE_explicit_approx
    (hRH : ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1 / 2)
    {V u : ℝ} (hV : 10 ^ 6 ≤ V) (hu : V ≤ u) :
    let h := 1 / V
    let T := Real.exp u * V ^ 2
    |avgE u h +
      (∑ ρ ∈ Zfull T,
        (analyticOrderNatAt riemannZeta ρ : ℝ) *
          (Complex.exp ((u * ρ.im : ℝ) * I) / ρ).re * hatFT (ρ.im * h))| ≤ 2 := by
  intro h T
  have hh0 : 0 < h := one_div_pos.mpr (by linarith)
  have hh1 : h ≤ 1 := by dsimp [h]; rw [div_le_one (by linarith)]; linarith
  have hT3 : 3 ≤ T := by
    have heu : 3 ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    have hV2 : (1 : ℝ) ≤ V ^ 2 := by nlinarith
    dsimp [T]; nlinarith
  have hZre : ∀ ρ ∈ Zfull T, ρ.re = 1 / 2 := fun ρ hρ => by
    have hm := (mem_Zfull_iff hT3 ρ).mp hρ
    exact hRH ρ hm.1 hm.2.1 hm.2.2.2
  let F (v : ℝ) : ℂ := ((psi1 (Real.exp v) - Real.exp (2 * v) / 2 : ℝ) : ℂ)
  let Zsum (v : ℝ) : ℂ :=
    ∑ ρ ∈ Zfull T, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
      ((Real.exp v : ℝ) : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))
  let Rem (v : ℝ) : ℂ := F v + Zsum v
  have hF_cont : Continuous F := Complex.continuous_ofReal.comp
    (continuous_psi1_exp.sub ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).div_const 2))
  have hZterm_cont : ∀ ρ ∈ Zfull T,
      Continuous (fun v : ℝ => ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
        ((Real.exp v : ℝ) : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))) := by
    intro ρ _
    have hcp : ∀ v : ℝ, ((Real.exp v : ℝ) : ℂ) ^ (ρ + 1) = Complex.exp ((v : ℂ) * (ρ + 1)) := by
      intro v
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos v).ne')]
      rw [← Complex.ofReal_log (Real.exp_pos v).le, Real.log_exp]
    simp_rw [hcp]
    fun_prop
  have hZsum_cont : Continuous Zsum := by
    dsimp [Zsum]
    have hgen : ∀ S : Finset ℂ, (∀ ρ ∈ S, Continuous (fun v : ℝ =>
        ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
          ((Real.exp v : ℝ) : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1)))) →
        Continuous (fun v : ℝ => ∑ ρ ∈ S,
          ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
            ((Real.exp v : ℝ) : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp only [Finset.sum_empty]; exact continuous_const
      | @insert a s ha ih =>
        intro hS
        have heq : (fun v : ℝ => ∑ ρ ∈ insert a s,
            ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
              ((Real.exp v : ℝ) : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))) =
            (fun v : ℝ => ((analyticOrderNatAt riemannZeta a : ℕ) : ℂ) *
              ((Real.exp v : ℝ) : ℂ) ^ (a + 1) / (a * (a + 1)) +
              ∑ ρ ∈ s, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
                ((Real.exp v : ℝ) : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))) := by
          ext v; exact Finset.sum_insert ha
        rw [heq]
        exact (hS a (Finset.mem_insert_self a s)).add
          (ih fun ρ hρ => hS ρ (Finset.mem_insert_of_mem hρ))
    exact hgen (Zfull T) hZterm_cont
  have hRem_id : Lc u h Rem = Lc u h F + Lc u h Zsum := by
    have hsub := Lc_sub (u := u) (h := h) hF_cont hZsum_cont.neg
    have hneg : Lc u h (fun v => -Zsum v) = -Lc u h Zsum := by
      unfold Lc
      simp only [neg_mul, intervalIntegral.integral_neg]
      ring
    calc Lc u h Rem = Lc u h (fun v => F v - (-Zsum v)) := by congr 1; ext v; dsimp [Rem]; ring
      _ = Lc u h F - Lc u h (fun v => -Zsum v) := hsub
      _ = Lc u h F + Lc u h Zsum := by rw [hneg]; ring
  have hLF : Lc u h F = (avgE u h : ℂ) := by
    rw [Lc_ofReal, Lr_psi1_sub_half_sq hh0]
  have hLZ : Lc u h Zsum =
      ∑ ρ ∈ Zfull T, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
        ((Complex.exp ((u * ρ.im : ℝ) * I) / ρ) * (hatFT (ρ.im * h) : ℂ)) := by
    unfold Zsum
    rw [Lc_finset_sum _ _ hZterm_cont]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have hcmul : Lc u h (fun v => ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
        (((Real.exp v : ℝ) : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1)))) =
        ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
        Lc u h (fun v => (((Real.exp v : ℝ) : ℂ) ^ (ρ + 1)) / (ρ * (ρ + 1))) := by
      unfold Lc
      simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
      ring
    have hrew : (fun v => ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
        ((Real.exp v : ℝ) : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1))) =
        (fun v => ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
        (((Real.exp v : ℝ) : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1)))) := by ext v; ring
    rw [hrew, hcmul, Lc_zero_term hh0 (hZre ρ hρ)]
  have hRem_re : (Lc u h Rem).re = avgE u h +
      ∑ ρ ∈ Zfull T, (analyticOrderNatAt riemannZeta ρ : ℝ) *
        (Complex.exp ((u * ρ.im : ℝ) * I) / ρ).re * hatFT (ρ.im * h) := by
    rw [hRem_id, hLF, hLZ, Complex.add_re, Complex.ofReal_re, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun ρ _ => ?_
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero]
    ring
  rw [← hRem_re]
  refine (Complex.abs_re_le_norm (Lc u h Rem)).trans ?_
  have hRem_pt : ∀ v ∈ Set.Icc (u - h) (u + h),
      ‖Rem v‖ ≤ 2 * Real.exp (2 * v) * (Real.log T + 5) / T + 4 * Real.exp v := by
    intro v hv
    have hexp2 : 2 ≤ Real.exp v := by
      have : 2 ≤ v := by linarith [hv.1]
      linarith [Real.add_one_le_exp v]
    have hbd := explicit_psi1_bound hexp2 hT3
    have he2 : (Real.exp v) ^ 2 = Real.exp (2 * v) := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [he2] at hbd
    have hEq : Rem v =
        ((psi1 (Real.exp v) : ℝ) : ℂ) -
          (((Real.exp (2 * v) / 2 : ℝ) : ℂ) - Zsum v) := by
      dsimp [Rem, F, Zsum]
      push_cast; ring
    rw [hEq]
    simpa only [psi1, Zsum] using hbd
  have hC_bound : ∀ v ∈ Set.Icc (u - h) (u + h),
      (3 / h ^ 2) * Real.exp (-(3 / 2 : ℝ) * v) *
        (2 * Real.exp (2 * v) * (Real.log T + 5) / T + 4 * Real.exp v) ≤
      1 / h := by
    intro v hv
    have heA : Real.exp (-(3 / 2 : ℝ) * v) * Real.exp (2 * v) = Real.exp (v / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have heB : Real.exp (-(3 / 2 : ℝ) * v) * Real.exp v = Real.exp (-(v / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hrew : (3 / h ^ 2) * Real.exp (-(3 / 2 : ℝ) * v) *
        (2 * Real.exp (2 * v) * (Real.log T + 5) / T + 4 * Real.exp v) =
        (6 * Real.exp (v / 2) * (Real.log T + 5) / (h * T) +
         12 * Real.exp (-(v / 2)) / h) / h := by
      have h1 : (3 / h ^ 2) * Real.exp (-(3 / 2 : ℝ) * v) *
          (2 * Real.exp (2 * v) * (Real.log T + 5) / T + 4 * Real.exp v) =
          6 * (Real.exp (-(3 / 2 : ℝ) * v) * Real.exp (2 * v)) * (Real.log T + 5) / (h ^ 2 * T) +
          12 * (Real.exp (-(3 / 2 : ℝ) * v) * Real.exp v) / h ^ 2 := by ring
      rw [h1, heA, heB]
      field_simp [hh0.ne']
    rw [hrew]
    apply div_le_div_of_nonneg_right _ hh0.le
    have hv_upper : Real.exp (v / 2) ≤ Real.exp ((u + 1) / 2) :=
      Real.exp_le_exp.mpr (by linarith [hv.2])
    have hv_lower : Real.exp (-(v / 2)) ≤ Real.exp (-(u - 1) / 2) :=
      Real.exp_le_exp.mpr (by linarith [hv.1])
    have hlogT : Real.log T + 5 ≤ 4 * u := by
      have h1 : Real.log T = u + 2 * Real.log V := by
        dsimp [T]
        rw [Real.log_mul (Real.exp_pos u).ne' (by positivity), Real.log_exp, Real.log_pow]
        norm_num
      have h2 : Real.log V ≤ V := by linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < V)]
      linarith
    have hehalf : Real.exp (1 / 2) ≤ 3 := by
      calc Real.exp (1 / 2) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
        _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have hexpu : u ^ 2 / 16 ≤ Real.exp (u / 2) := exp_quarter_sq_bound (by linarith)
    have hterm1 : 6 * Real.exp (v / 2) * (Real.log T + 5) / (h * T) ≤ 1 / 2 := by
      have hHT : h * T = Real.exp u * V := by dsimp [h, T]; field_simp [(by linarith : V ≠ 0)]
      rw [hHT]
      have hsplit : Real.exp ((u + 1) / 2) / Real.exp u = Real.exp (1 / 2) / Real.exp (u / 2) := by
        rw [div_eq_div_iff (Real.exp_pos _).ne' (Real.exp_pos _).ne', ← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      have hnum : 6 * Real.exp (v / 2) * (Real.log T + 5) / (Real.exp u * V) ≤
          6 * (Real.exp (1 / 2) / Real.exp (u / 2)) * (4 * u) / V := by
        have hpos_log : 0 ≤ Real.log T + 5 := by
          have : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
          linarith
        have : 6 * Real.exp (v / 2) * (Real.log T + 5) / (Real.exp u * V) ≤
            6 * Real.exp ((u + 1) / 2) * (4 * u) / (Real.exp u * V) := by gcongr
        calc 6 * Real.exp (v / 2) * (Real.log T + 5) / (Real.exp u * V)
            ≤ 6 * Real.exp ((u + 1) / 2) * (4 * u) / (Real.exp u * V) := this
          _ = 6 * (Real.exp ((u + 1) / 2) / Real.exp u) * (4 * u) / V := by ring
          _ = 6 * (Real.exp (1 / 2) / Real.exp (u / 2)) * (4 * u) / V := by rw [hsplit]
      refine hnum.trans ?_
      rw [show 6 * (Real.exp (1 / 2) / Real.exp (u / 2)) * (4 * u) / V =
        (24 * Real.exp (1 / 2) * u) / (V * Real.exp (u / 2)) by ring]
      rw [div_le_iff₀ (by positivity)]
      have h1 : 24 * Real.exp (1 / 2) * u ≤ 72 * u := by nlinarith
      have h2 : (1 / 2 : ℝ) * (V * (u ^ 2 / 16)) ≤ (1 / 2 : ℝ) * (V * Real.exp (u / 2)) := by
        gcongr
      nlinarith
    have hterm2 : 12 * Real.exp (-(v / 2)) / h ≤ 1 / 2 := by
      have hsplit : Real.exp (-(u - 1) / 2) = Real.exp (1 / 2) / Real.exp (u / 2) := by
        rw [eq_div_iff (Real.exp_pos _).ne', ← Real.exp_add]; congr 1; ring
      have h1 : 12 * Real.exp (-(v / 2)) / h ≤ 12 * V * (Real.exp (1 / 2) / Real.exp (u / 2)) := by
        dsimp [h]
        rw [show 12 * Real.exp (-(v / 2)) / (1 / V) = 12 * V * Real.exp (-(v / 2)) by
          field_simp [(by linarith : V ≠ 0)], ← hsplit]
        nlinarith
      refine h1.trans ?_
      rw [show 12 * V * (Real.exp (1 / 2) / Real.exp (u / 2)) =
        (12 * V * Real.exp (1 / 2)) / Real.exp (u / 2) by ring]
      rw [div_le_iff₀ (Real.exp_pos _)]
      have h2 : 12 * V * Real.exp (1 / 2) ≤ 36 * u := by nlinarith
      nlinarith
    linarith
  have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hL_norm : ‖∫ v in (u - h)..u, Rem v * (wL' u h v : ℂ)‖ ≤ 1 := by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := u - h) (b := u)
      (C := 1 / h) (f := fun v => Rem v * (wL' u h v : ℂ)) ?_
    · calc ‖∫ v in (u - h)..u, Rem v * (wL' u h v : ℂ)‖
          ≤ (1 / h) * |u - (u - h)| := hbd
        _ = (1 / h) * h := by rw [show u - (u - h) = h by ring, abs_of_pos hh0]
        _ = 1 := one_div_mul_cancel hh0.ne'
    · intro v hv
      rw [Set.uIoc_of_le (by linarith)] at hv
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hv_icc : v ∈ Set.Icc (u - h) (u + h) := ⟨hv.1.le, by linarith [hv.2]⟩
      have hbd_nn : 0 ≤ 2 * Real.exp (2 * v) * (Real.log T + 5) / T + 4 * Real.exp v := by positivity
      calc ‖Rem v‖ * |wL' u h v|
          ≤ (2 * Real.exp (2 * v) * (Real.log T + 5) / T + 4 * Real.exp v) *
              ((3 / h ^ 2) * Real.exp (-(3 / 2 : ℝ) * v)) :=
            mul_le_mul (hRem_pt v hv_icc) (abs_wL'_le hh0 hh1 hv.1.le hv.2)
              (abs_nonneg _) hbd_nn
        _ = (3 / h ^ 2) * Real.exp (-(3 / 2 : ℝ) * v) *
              (2 * Real.exp (2 * v) * (Real.log T + 5) / T + 4 * Real.exp v) := by ring
        _ ≤ 1 / h := hC_bound v hv_icc
  have hR_norm : ‖∫ v in u..(u + h), Rem v * (wR' u h v : ℂ)‖ ≤ 1 := by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := u + h)
      (C := 1 / h) (f := fun v => Rem v * (wR' u h v : ℂ)) ?_
    · calc ‖∫ v in u..(u + h), Rem v * (wR' u h v : ℂ)‖
          ≤ (1 / h) * |(u + h) - u| := hbd
        _ = (1 / h) * h := by rw [show (u + h) - u = h by ring, abs_of_pos hh0]
        _ = 1 := one_div_mul_cancel hh0.ne'
    · intro v hv
      rw [Set.uIoc_of_le (by linarith)] at hv
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hv_icc : v ∈ Set.Icc (u - h) (u + h) := ⟨by linarith [hv.1], hv.2⟩
      have hbd_nn : 0 ≤ 2 * Real.exp (2 * v) * (Real.log T + 5) / T + 4 * Real.exp v := by positivity
      calc ‖Rem v‖ * |wR' u h v|
          ≤ (2 * Real.exp (2 * v) * (Real.log T + 5) / T + 4 * Real.exp v) *
              ((3 / h ^ 2) * Real.exp (-(3 / 2 : ℝ) * v)) :=
            mul_le_mul (hRem_pt v hv_icc) (abs_wR'_le hh0 hh1 hv.1.le hv.2)
              (abs_nonneg _) hbd_nn
        _ = (3 / h ^ 2) * Real.exp (-(3 / 2 : ℝ) * v) *
              (2 * Real.exp (2 * v) * (Real.log T + 5) / T + 4 * Real.exp v) := by ring
        _ ≤ 1 / h := hC_bound v hv_icc
  unfold Lc
  rw [norm_neg]
  calc ‖(∫ v in (u - h)..u, Rem v * (wL' u h v : ℂ)) +
          (∫ v in u..(u + h), Rem v * (wR' u h v : ℂ))‖
      ≤ ‖∫ v in (u - h)..u, Rem v * (wL' u h v : ℂ)‖ +
        ‖∫ v in u..(u + h), Rem v * (wR' u h v : ℂ)‖ := norm_add_le _ _
    _ ≤ 1 + 1 := add_le_add hL_norm hR_norm
    _ = 2 := by norm_num

/-! ### Section 7: Pairing conjugate zeros and simplifying to ∑ sin(γ u) / γ -/

private lemma re_exp_I_div_half_add_I (u γ : ℝ) :
    (Complex.exp ((u * γ : ℝ) * I) / ((1 / 2 : ℂ) + (γ : ℂ) * I)).re =
      ((1 / 2 : ℝ) * Real.cos (γ * u) + γ * Real.sin (γ * u)) / (1 / 4 + γ ^ 2) := by
  have hexp : Complex.exp ((u * γ : ℝ) * I) = (Real.cos (γ * u) : ℂ) + (Real.sin (γ * u) : ℂ) * I := by
    rw [show u * γ = γ * u by ring]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hexp, Complex.div_re]
  have hns : Complex.normSq ((1 / 2 : ℂ) + (γ : ℂ) * I) = 1 / 4 + γ ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re, Complex.mul_re,
      Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
      sub_zero, add_zero, Complex.add_im, Complex.div_ofNat_im, Complex.one_im, zero_div,
      Complex.mul_im, zero_add]
    ring
  rw [hns]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
    zero_add, Complex.div_ofNat_re, Complex.one_re, Complex.div_ofNat_im, Complex.one_im, zero_div]
  ring

private lemma abs_re_div_sub_sin_div_le {u γ : ℝ} (hγ : 3 < γ) :
    |(Complex.exp ((u * γ : ℝ) * I) / ((1 / 2 : ℂ) + (γ : ℂ) * I)).re - Real.sin (γ * u) / γ| ≤
      1 / γ ^ 2 := by
  rw [re_exp_I_div_half_add_I]
  have hγ0 : 0 < γ := by linarith
  have hden : 0 < 1 / 4 + γ ^ 2 := by positivity
  have hdiff : ((1 / 2 : ℝ) * Real.cos (γ * u) + γ * Real.sin (γ * u)) / (1 / 4 + γ ^ 2) -
      Real.sin (γ * u) / γ =
      ((1 / 2 : ℝ) * γ * Real.cos (γ * u) - (1 / 4 : ℝ) * Real.sin (γ * u)) /
        (γ * (1 / 4 + γ ^ 2)) := by
    field_simp [hγ0.ne', hden.ne']; ring
  rw [hdiff, abs_div, abs_of_pos (mul_pos hγ0 hden)]
  have hnum : |(1 / 2 : ℝ) * γ * Real.cos (γ * u) - (1 / 4 : ℝ) * Real.sin (γ * u)| ≤ γ := by
    calc |(1 / 2 : ℝ) * γ * Real.cos (γ * u) - (1 / 4 : ℝ) * Real.sin (γ * u)|
        ≤ |(1 / 2 : ℝ) * γ * Real.cos (γ * u)| + |(1 / 4 : ℝ) * Real.sin (γ * u)| :=
          abs_sub _ _
      _ = (1 / 2 : ℝ) * γ * |Real.cos (γ * u)| + (1 / 4 : ℝ) * |Real.sin (γ * u)| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
            abs_of_pos hγ0, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      _ ≤ (1 / 2 : ℝ) * γ * 1 + (1 / 4 : ℝ) * 1 := by
          gcongr
          · exact Real.abs_cos_le_one _
          · exact Real.abs_sin_le_one _
      _ ≤ γ := by linarith
  calc |(1 / 2 : ℝ) * γ * Real.cos (γ * u) - (1 / 4 : ℝ) * Real.sin (γ * u)| /
        (γ * (1 / 4 + γ ^ 2))
      ≤ γ / (γ * (1 / 4 + γ ^ 2)) := div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ γ / (γ * γ ^ 2) := by
        apply div_le_div_of_nonneg_left hγ0.le (by positivity)
        nlinarith
    _ = 1 / γ ^ 2 := by field_simp [hγ0.ne']

private noncomputable def mHalf : ℕ := analyticOrderNatAt riemannZeta (1 / 2 : ℂ)

private noncomputable def C0 : ℝ := 64 + 2 * (mHalf : ℝ)

private lemma avgE_sine_approx
    (hRH : ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1 / 2)
    {V u : ℝ} (hV : 10 ^ 6 ≤ V) (hu : V ≤ u) :
    let h := 1 / V
    let T := Real.exp u * V ^ 2
    |avgE u h +
      2 * ∑ ρ ∈ (Zpos T).filter (fun ρ => 3 < ρ.im),
        (analyticOrderNatAt riemannZeta ρ : ℝ) * (Real.sin (ρ.im * u) / ρ.im) *
          hatFT (ρ.im * h)| ≤ C0 := by
  intro h T
  have hT3 : 3 ≤ T := by
    have heu : 3 ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    have hV2 : (1 : ℝ) ≤ V ^ 2 := by nlinarith
    dsimp [T]; nlinarith
  have hZre : ∀ ρ ∈ Zfull T, ρ.re = 1 / 2 := fun ρ hρ => by
    have hm := (mem_Zfull_iff hT3 ρ).mp hρ
    exact hRH ρ hm.1 hm.2.1 hm.2.2.2
  have hZeq : ∀ ρ ∈ Zfull T, ρ = (1 / 2 : ℂ) + (ρ.im : ℂ) * I := fun ρ hρ => by
    apply Complex.ext
    · simp [hZre ρ hρ]
    · simp
  let term (ρ : ℂ) : ℝ :=
    (analyticOrderNatAt riemannZeta ρ : ℝ) *
      (Complex.exp ((u * ρ.im : ℝ) * I) / ρ).re * hatFT (ρ.im * h)
  let Z0 := (Zfull T).filter (fun ρ => ρ.im = 0)
  let Zneg := (Zfull T).filter (fun ρ => ρ.im < 0)
  have hpart : ∑ ρ ∈ Zfull T, term ρ =
      (∑ ρ ∈ Z0, term ρ) + (∑ ρ ∈ Zpos T, term ρ) + (∑ ρ ∈ Zneg, term ρ) := by
    have h1 : ∑ ρ ∈ Zfull T, term ρ =
        (∑ ρ ∈ (Zfull T).filter (fun ρ => ρ.im = 0), term ρ) +
        (∑ ρ ∈ (Zfull T).filter (fun ρ => ¬ ρ.im = 0), term ρ) :=
      (Finset.sum_filter_add_sum_filter_not (Zfull T) (fun ρ => ρ.im = 0) term).symm
    have h2 : ∑ ρ ∈ (Zfull T).filter (fun ρ => ¬ ρ.im = 0), term ρ =
        (∑ ρ ∈ Zpos T, term ρ) + (∑ ρ ∈ Zneg, term ρ) := by
      have hsub := (Finset.sum_filter_add_sum_filter_not
        ((Zfull T).filter (fun ρ => ¬ ρ.im = 0)) (fun ρ => 0 < ρ.im) term).symm
      rw [hsub]
      congr 1
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext ρ; simp only [Zpos, Finset.mem_filter]
        exact ⟨fun ⟨⟨h, _⟩, hp⟩ => ⟨h, hp⟩, fun ⟨h, hp⟩ => ⟨⟨h, hp.ne'⟩, hp⟩⟩
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext ρ; simp only [Zneg, Finset.mem_filter]
        exact ⟨fun ⟨⟨h, hne⟩, hnp⟩ => ⟨h, lt_of_le_of_ne (not_lt.mp hnp) hne⟩,
          fun ⟨h, hn⟩ => ⟨⟨h, hn.ne⟩, not_lt.mpr hn.le⟩⟩
    rw [h1, h2, add_assoc]
  have hneg_eq_pos : ∑ ρ ∈ Zneg, term ρ = ∑ ρ ∈ Zpos T, term ρ := by
    refine Finset.sum_nbij (starRingEnd ℂ) ?_ ?_ ?_ ?_
    · intro ρ hρ
      have h1 := Finset.mem_filter.mp hρ
      have hm := (mem_Zfull_iff hT3 ρ).mp h1.1
      rw [mem_Zpos_iff hT3]
      refine ⟨by simpa using hm.1, by simpa using hm.2.1, by simp [h1.2], ?_, ?_⟩
      · simp only [Complex.conj_im]
        have : |ρ.im| = -ρ.im := abs_of_neg h1.2
        linarith [hm.2.2.1]
      · rw [riemannZeta_conj, hm.2.2.2, RingHom.map_zero]
    · intro a _ b _ hab
      exact (starRingEnd ℂ).injective hab
    · intro ρ hρ
      have hm := (mem_Zpos_iff hT3 ρ).mp hρ
      refine ⟨(starRingEnd ℂ) ρ, ?_, Complex.conj_conj ρ⟩
      rw [Finset.mem_coe, Finset.mem_filter, mem_Zfull_iff hT3]
      refine ⟨⟨by simpa using hm.1, by simpa using hm.2.1, ?_, ?_⟩, ?_⟩
      · simp only [Complex.conj_im, abs_neg, abs_of_pos hm.2.2.1]
        exact hm.2.2.2.1
      · rw [riemannZeta_conj, hm.2.2.2.2, RingHom.map_zero]
      · simp [hm.2.2.1]
    · intro ρ hρ
      have hρF : ρ ∈ Zfull T := (Finset.mem_filter.mp hρ).1
      have hρne1 : ρ ≠ 1 := by
        intro heq; have hm := (mem_Zfull_iff hT3 ρ).mp hρF; rw [heq] at hm; norm_num at hm
      have hcF : (starRingEnd ℂ) ρ ∈ Zfull T := by
        have hm := (mem_Zfull_iff hT3 ρ).mp hρF
        rw [mem_Zfull_iff hT3]
        exact ⟨by simpa using hm.1, by simpa using hm.2.1, by simpa using hm.2.2.1,
          by rw [riemannZeta_conj, hm.2.2.2, RingHom.map_zero]⟩
      set γ : ℝ := ρ.im
      have h1 : ρ = (1 / 2 : ℂ) + (γ : ℂ) * I := hZeq ρ hρF
      have h2 : (starRingEnd ℂ) ρ = (1 / 2 : ℂ) + ((-γ : ℝ) : ℂ) * I := by
        simpa [Complex.conj_im, γ] using hZeq ((starRingEnd ℂ) ρ) hcF
      have hre_eq : (Complex.exp ((u * γ : ℝ) * I) / ρ).re =
          (Complex.exp ((u * (-γ) : ℝ) * I) / (starRingEnd ℂ) ρ).re := by
        rw [h2, h1, re_exp_I_div_half_add_I, re_exp_I_div_half_add_I]
        simp only [neg_mul, Real.cos_neg, Real.sin_neg, neg_sq]
        ring
      dsimp [term]
      rw [analyticOrderNatAt_riemannZeta_conj hρne1, neg_mul, hatFT_neg]
      change (analyticOrderNatAt riemannZeta ρ : ℝ) * (Complex.exp ((u * γ : ℝ) * I) / ρ).re *
          hatFT (γ * h) =
        (analyticOrderNatAt riemannZeta ρ : ℝ) * (Complex.exp ((u * (-γ) : ℝ) * I) / (starRingEnd ℂ) ρ).re *
          hatFT (γ * h)
      rw [hre_eq]
  have hZ0_bd : |∑ ρ ∈ Z0, term ρ| ≤ 2 * (mHalf : ℝ) := by
    have hsub : Z0 ⊆ {(1 / 2 : ℂ)} := by
      intro ρ hρ
      have h1 := Finset.mem_filter.mp hρ
      rw [Finset.mem_singleton]
      apply Complex.ext
      · simp [hZre ρ h1.1]
      · simp [h1.2]
    by_cases hmem : (1 / 2 : ℂ) ∈ Z0
    · have heq : Z0 = {(1 / 2 : ℂ)} := Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hmem)
      rw [heq, Finset.sum_singleton]
      dsimp [term, mHalf]
      have hre : (Complex.exp ((u * (1 / 2 : ℂ).im : ℝ) * I) / (1 / 2 : ℂ)).re = 2 := by
        simp
      have him : (1 / 2 : ℂ).im = 0 := by simp
      rw [hre, him, zero_mul, hatFT_zero, mul_one, abs_of_nonneg (by positivity)]
      ring_nf; rfl
    · have hemp : Z0 = ∅ := by
        ext ρ; simp only [Finset.notMem_empty, iff_false]
        intro hρ
        have := Finset.mem_singleton.mp (hsub hρ)
        exact hmem (this ▸ hρ)
      rw [hemp, Finset.sum_empty, abs_zero]
      positivity
  have hpos_split : ∑ ρ ∈ Zpos T, term ρ =
      (∑ ρ ∈ (Zpos T).filter (fun ρ => ρ.im ≤ 3), term ρ) +
      (∑ ρ ∈ (Zpos T).filter (fun ρ => 3 < ρ.im), term ρ) := by
    have hp := (Finset.sum_filter_add_sum_filter_not (Zpos T) (fun ρ => ρ.im ≤ 3) term).symm
    rw [hp]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext ρ; simp [not_le]
  have hlow_bd : |∑ ρ ∈ (Zpos T).filter (fun ρ => ρ.im ≤ 3), term ρ| ≤ 16 := by
    have hsub : (Zpos T).filter (fun ρ => ρ.im ≤ 3) ⊆ Zpos 3 := by
      intro ρ hρ
      have h1 := Finset.mem_filter.mp hρ
      have hm := (mem_Zpos_iff hT3 ρ).mp h1.1
      rw [mem_Zpos_iff (by norm_num)]
      exact ⟨hm.1, hm.2.1, hm.2.2.1, h1.2, hm.2.2.2.2⟩
    calc |∑ ρ ∈ (Zpos T).filter (fun ρ => ρ.im ≤ 3), term ρ|
        ≤ ∑ ρ ∈ (Zpos T).filter (fun ρ => ρ.im ≤ 3), |term ρ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ ρ ∈ (Zpos T).filter (fun ρ => ρ.im ≤ 3),
            2 * (analyticOrderNatAt riemannZeta ρ : ℝ) := by
          refine Finset.sum_le_sum fun ρ hρ => ?_
          have hρF : ρ ∈ Zfull T := (Finset.mem_filter.mp (Finset.mem_filter.mp hρ).1).1
          dsimp [term]
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
            abs_of_nonneg (hatFT_nonneg _)]
          have hnorm : |(Complex.exp ((u * ρ.im : ℝ) * I) / ρ).re| ≤ 2 := by
            refine (Complex.abs_re_le_norm _).trans ?_
            rw [norm_div, Complex.norm_exp_ofReal_mul_I]
            have hge : (1 / 2 : ℝ) ≤ ‖ρ‖ := by
              calc (1 / 2 : ℝ) = |ρ.re| := by rw [hZre ρ hρF]; norm_num
                _ ≤ ‖ρ‖ := Complex.abs_re_le_norm ρ
            rw [div_le_iff₀ (by linarith)]
            linarith
          have hhat_nn : 0 ≤ hatFT (ρ.im * h) := hatFT_nonneg _
          have hhat1 : hatFT (ρ.im * h) ≤ 1 := hatFT_le_one _
          calc (analyticOrderNatAt riemannZeta ρ : ℝ) *
                |(Complex.exp ((u * ρ.im : ℝ) * I) / ρ).re| * hatFT (ρ.im * h)
              ≤ (analyticOrderNatAt riemannZeta ρ : ℝ) * 2 * hatFT (ρ.im * h) := by gcongr
            _ ≤ (analyticOrderNatAt riemannZeta ρ : ℝ) * 2 * 1 :=
                mul_le_mul_of_nonneg_left hhat1 (by positivity)
            _ = 2 * (analyticOrderNatAt riemannZeta ρ : ℝ) := by ring
      _ ≤ ∑ ρ ∈ Zpos 3, 2 * (analyticOrderNatAt riemannZeta ρ : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = 2 * zeroCount 3 := by rw [← Finset.mul_sum, zeroCount_eq_sum]
      _ ≤ 16 := by linarith [zeroCount_three_le]
  have hmid_diff : |∑ ρ ∈ (Zpos T).filter (fun ρ => 3 < ρ.im), term ρ -
      ∑ ρ ∈ (Zpos T).filter (fun ρ => 3 < ρ.im),
        (analyticOrderNatAt riemannZeta ρ : ℝ) * (Real.sin (ρ.im * u) / ρ.im) *
          hatFT (ρ.im * h)| ≤ 12 := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ ρ ∈ (Zpos T).filter (fun ρ => 3 < ρ.im),
            (term ρ - (analyticOrderNatAt riemannZeta ρ : ℝ) *
              (Real.sin (ρ.im * u) / ρ.im) * hatFT (ρ.im * h))|
        ≤ ∑ ρ ∈ (Zpos T).filter (fun ρ => 3 < ρ.im),
            |term ρ - (analyticOrderNatAt riemannZeta ρ : ℝ) *
              (Real.sin (ρ.im * u) / ρ.im) * hatFT (ρ.im * h)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ ρ ∈ (Zpos T).filter (fun ρ => 3 < ρ.im),
            (analyticOrderNatAt riemannZeta ρ : ℝ) / ρ.im ^ 2 := by
          refine Finset.sum_le_sum fun ρ hρ => ?_
          have h1 := Finset.mem_filter.mp hρ
          have hρF : ρ ∈ Zfull T := (Finset.mem_filter.mp h1.1).1
          dsimp [term]
          rw [show (analyticOrderNatAt riemannZeta ρ : ℝ) *
              (Complex.exp ((u * ρ.im : ℝ) * I) / ρ).re * hatFT (ρ.im * h) -
              (analyticOrderNatAt riemannZeta ρ : ℝ) * (Real.sin (ρ.im * u) / ρ.im) *
                hatFT (ρ.im * h) =
              (analyticOrderNatAt riemannZeta ρ : ℝ) *
                ((Complex.exp ((u * ρ.im : ℝ) * I) / ρ).re - Real.sin (ρ.im * u) / ρ.im) *
                hatFT (ρ.im * h) by ring]
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
            abs_of_nonneg (hatFT_nonneg _)]
          set γ : ℝ := ρ.im
          have h1ρ : ρ = (1 / 2 : ℂ) + (γ : ℂ) * I := hZeq ρ hρF
          have hdiff_le : |(Complex.exp ((u * γ : ℝ) * I) / ρ).re - Real.sin (γ * u) / γ| ≤
              1 / γ ^ 2 := by
            rw [h1ρ]
            exact abs_re_div_sub_sin_div_le h1.2
          have hhat_nn : 0 ≤ hatFT (γ * h) := hatFT_nonneg _
          have hhat1 : hatFT (γ * h) ≤ 1 := hatFT_le_one _
          calc (analyticOrderNatAt riemannZeta ρ : ℝ) *
                |(Complex.exp ((u * γ : ℝ) * I) / ρ).re - Real.sin (γ * u) / γ| *
                hatFT (γ * h)
              ≤ (analyticOrderNatAt riemannZeta ρ : ℝ) * (1 / γ ^ 2) * hatFT (γ * h) := by
                gcongr
            _ ≤ (analyticOrderNatAt riemannZeta ρ : ℝ) * (1 / γ ^ 2) * 1 :=
                mul_le_mul_of_nonneg_left hhat1 (by positivity)
            _ = (analyticOrderNatAt riemannZeta ρ : ℝ) / γ ^ 2 := by ring
      _ ≤ 12 := sum_inv_sq_le_twelve hT3
  have hexp := avgE_explicit_approx hRH hV hu
  dsimp only [h, T] at hexp ⊢
  change |avgE u h + ∑ ρ ∈ Zfull T, term ρ| ≤ 2 at hexp
  set s0 : ℝ := ∑ ρ ∈ Z0, term ρ
  set slow : ℝ := ∑ ρ ∈ (Zpos T).filter (fun ρ => ρ.im ≤ 3), term ρ
  set smid : ℝ := ∑ ρ ∈ (Zpos T).filter (fun ρ => 3 < ρ.im), term ρ
  set smain : ℝ := ∑ ρ ∈ (Zpos T).filter (fun ρ => 3 < ρ.im),
    (analyticOrderNatAt riemannZeta ρ : ℝ) * (Real.sin (ρ.im * u) / ρ.im) * hatFT (ρ.im * h)
  have hsum_eq : ∑ ρ ∈ Zfull T, term ρ = s0 + 2 * slow + 2 * smid := by
    rw [hpart, hneg_eq_pos, hpos_split]; ring
  rw [hsum_eq] at hexp
  set E0 : ℝ := avgE u h + (s0 + 2 * slow + 2 * smid)
  have halg : avgE u h + 2 * smain = E0 + (-s0) + (-2 * slow) + (-2 * (smid - smain)) := by
    dsimp [E0]; ring
  rw [halg]
  have ha1 := abs_add_le (E0 + (-s0) + (-2 * slow)) (-2 * (smid - smain))
  have ha2 := abs_add_le (E0 + (-s0)) (-2 * slow)
  have ha3 := abs_add_le E0 (-s0)
  have ha4 : |-s0| = |s0| := abs_neg s0
  have ha5 : |-2 * slow| = 2 * |slow| := by rw [abs_mul, abs_neg, abs_of_pos (by norm_num)]
  have ha6 : |-2 * (smid - smain)| = 2 * |smid - smain| := by
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num)]
  dsimp [C0]
  linarith

/-! ### Section 8: Dirichlet's simultaneous approximation theorem -/

private lemma dirichlet_simultaneous (S : Finset ℂ) {U0 : ℝ} (_hU0 : 0 < U0)
    {M : ℕ} (hM : 1 ≤ M) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ M ^ S.card ∧
      ∀ ρ ∈ S, ∃ m : ℤ,
        |ρ.im * ((k : ℝ) * U0) - (m : ℝ) * (2 * Real.pi)| ≤ 2 * Real.pi / (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let box : Fin (M ^ S.card + 1) → ({ρ : ℂ // ρ ∈ S} → Fin M) := fun j ρ =>
    let x := Int.fract (((j : ℕ) : ℝ) * U0 * ρ.1.im / (2 * Real.pi))
    ⟨⌊(M : ℝ) * x⌋₊, by
      have hx1 : x < 1 := Int.fract_lt_one _
      have hlt : (M : ℝ) * x < (M : ℝ) := by nlinarith
      exact (Nat.floor_lt (mul_nonneg hMpos.le (Int.fract_nonneg _))).mpr hlt⟩
  have hcard : Fintype.card ({ρ : ℂ // ρ ∈ S} → Fin M) <
      Fintype.card (Fin (M ^ S.card + 1)) := by
    simp
  obtain ⟨j1, j2, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt box hcard
  have hne_val : j1.1 ≠ j2.1 := fun h => hne (Fin.ext h)
  wlog hlt : j1.1 < j2.1 generalizing j1 j2
  · exact this j2 j1 hne.symm heq.symm hne_val.symm (lt_of_le_of_ne (not_lt.mp hlt) hne_val.symm)
  refine ⟨j2.1 - j1.1, by omega, by have := j2.2; omega, ?_⟩
  intro ρ hρ
  let t1 := (j1.1 : ℝ) * U0 * ρ.im / (2 * Real.pi)
  let t2 := (j2.1 : ℝ) * U0 * ρ.im / (2 * Real.pi)
  have hbox_eq : ⌊(M : ℝ) * Int.fract t1⌋₊ = ⌊(M : ℝ) * Int.fract t2⌋₊ := by
    exact congrArg (fun f => (f ⟨ρ, hρ⟩).1) heq
  let b := ⌊(M : ℝ) * Int.fract t1⌋₊
  have hb1_le : (b : ℝ) ≤ (M : ℝ) * Int.fract t1 :=
    Nat.floor_le (mul_nonneg hMpos.le (Int.fract_nonneg _))
  have hb1_lt : (M : ℝ) * Int.fract t1 < (b : ℝ) + 1 := Nat.lt_floor_add_one _
  have hb2_le : (b : ℝ) ≤ (M : ℝ) * Int.fract t2 := by
    dsimp only [b]; rw [hbox_eq]; exact Nat.floor_le (mul_nonneg hMpos.le (Int.fract_nonneg _))
  have hb2_lt : (M : ℝ) * Int.fract t2 < (b : ℝ) + 1 := by
    dsimp only [b]; rw [hbox_eq]; exact Nat.lt_floor_add_one _
  have habs_fract : |Int.fract t2 - Int.fract t1| ≤ 1 / (M : ℝ) := by
    rw [le_div_iff₀ hMpos]
    rw [← abs_of_pos hMpos, ← abs_mul, abs_le]
    constructor <;> nlinarith
  refine ⟨⌊t2⌋ - ⌊t1⌋, ?_⟩
  have hcast : ((j2.1 - j1.1 : ℕ) : ℝ) = (j2.1 : ℝ) - (j1.1 : ℝ) := Nat.cast_sub hlt.le
  have hdiff : ρ.im * (((j2.1 - j1.1 : ℕ) : ℝ) * U0) -
      (((⌊t2⌋ - ⌊t1⌋ : ℤ) : ℝ) * (2 * Real.pi)) =
      (Int.fract t2 - Int.fract t1) * (2 * Real.pi) := by
    rw [hcast, Int.fract, Int.fract]
    have ht1 : t1 * (2 * Real.pi) = (j1.1 : ℝ) * U0 * ρ.im := div_mul_cancel₀ _ h2pi.ne'
    have ht2 : t2 * (2 * Real.pi) = (j2.1 : ℝ) * U0 * ρ.im := div_mul_cancel₀ _ h2pi.ne'
    push_cast
    calc ρ.im * (((j2.1 : ℝ) - (j1.1 : ℝ)) * U0) - (((⌊t2⌋ : ℝ) - (⌊t1⌋ : ℝ)) * (2 * Real.pi))
        = (t2 * (2 * Real.pi) - t1 * (2 * Real.pi)) -
            (((⌊t2⌋ : ℝ) - (⌊t1⌋ : ℝ)) * (2 * Real.pi)) := by rw [ht1, ht2]; ring
      _ = (t2 - (⌊t2⌋ : ℝ) - (t1 - (⌊t1⌋ : ℝ))) * (2 * Real.pi) := by ring
  rw [hdiff, abs_mul, abs_of_pos h2pi]
  calc |Int.fract t2 - Int.fract t1| * (2 * Real.pi)
      ≤ (1 / (M : ℝ)) * (2 * Real.pi) := mul_le_mul_of_nonneg_right habs_fract h2pi.le
    _ = 2 * Real.pi / (M : ℝ) := by ring

private lemma abs_sin_shift_sub_le {γ u0 s eps : ℝ} {m : ℤ}
    (happrox : |γ * u0 - (m : ℝ) * (2 * Real.pi)| ≤ eps) :
    |Real.sin (γ * (u0 + s)) - Real.sin (γ * s)| ≤ eps := by
  have hper : Real.sin (γ * (u0 + s)) = Real.sin ((γ * u0 - (m : ℝ) * (2 * Real.pi)) + γ * s) := by
    have h1 := Real.sin_add_int_mul_two_pi ((γ * u0 - (m : ℝ) * (2 * Real.pi)) + γ * s) m
    rw [← h1]
    congr 1; ring
  rw [hper]
  have hlip := Real.lipschitzWith_sin.dist_le_mul
    ((γ * u0 - (m : ℝ) * (2 * Real.pi)) + γ * s) (γ * s)
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hlip
  rw [show (γ * u0 - (m : ℝ) * (2 * Real.pi)) + γ * s - γ * s =
    γ * u0 - (m : ℝ) * (2 * Real.pi) by ring] at hlip
  exact hlip.trans happrox

/-! ### Section 9: Oscillatory lower bounds for avgE and pointwise extraction -/

private lemma exists_large_and_small_avgE
    (hRH : ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1 / 2)
    {V : ℝ} (hV1 : 10 ^ 9 ≤ V) (hV2 : Real.exp (250000 * C0) ≤ V) :
    let h := 1 / V
    let δ := 1 / (1000 * V)
    ∃ u0 : ℝ, V ≤ u0 ∧ u0 ≤ Real.exp (V ^ 4) ∧
      (1 / 100000 : ℝ) * Real.log V < avgE (u0 - δ) h ∧
      avgE (u0 + δ) h < -((1 / 100000 : ℝ) * Real.log V) := by
  intro h δ
  have hVpos : 0 < V := by linarith
  have hh0 : 0 < h := one_div_pos.mpr hVpos
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  let R0 : ℝ := 1000 * Real.pi * V
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hR0_ge : 3000 * V ≤ R0 := by dsimp [R0]; nlinarith
  have hR0_le : R0 ≤ 4000 * V := by dsimp [R0]; nlinarith
  have hR0_1000 : 1000 ≤ R0 := by linarith
  have hlogV_pos : 0 < Real.log V := Real.log_pos (by linarith)
  have hlogR0_le : Real.log R0 ≤ 2 * Real.log V := by
    have h4000 : R0 ≤ V ^ 2 := by nlinarith
    calc Real.log R0 ≤ Real.log (V ^ 2) := Real.log_le_log (by linarith) h4000
      _ = 2 * Real.log V := by rw [Real.log_pow]; norm_num
  let M : ℕ := Nat.ceil ((2 * 10 ^ 8 : ℝ) * Real.log V)
  have hM_ge : (2 * 10 ^ 8 : ℝ) * Real.log V ≤ (M : ℝ) := Nat.le_ceil _
  have hM1 : 1 ≤ M := by
    have hlog1 : (1 : ℝ) ≤ Real.log V := by
      have he : Real.exp 1 ≤ V := by linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log V := Real.log_le_log (Real.exp_pos 1) he
    have : (1 : ℝ) ≤ (M : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨k, hk1, hk_le, hdir⟩ :=
    dirichlet_simultaneous (Zpos R0) (U0 := V + 1) (by linarith) hM1
  let u0 : ℝ := (k : ℝ) * (V + 1)
  have hu0_ge : V + 1 ≤ u0 := by
    have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    dsimp [u0]; nlinarith
  have hM_le_Vsq : (M : ℝ) ≤ V ^ 2 := by
    have hceil : (M : ℝ) ≤ (2 * 10 ^ 8 : ℝ) * Real.log V + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg (by positivity) hlogV_pos.le)).le
    have hlogV_le : Real.log V ≤ V := by linarith [Real.log_le_sub_one_of_pos hVpos]
    nlinarith
  have hcard_le_Vsq : ((Zpos R0).card : ℝ) ≤ V ^ 2 := by
    have h1 := card_Zpos_le_zeroCount (T := R0) (by linarith)
    have h2 := zeroCount_upper (T := R0) (by linarith)
    have hlogV_sqrt : Real.log V ≤ 2 * Real.sqrt V := by
      have hsq : Real.sqrt V ^ 2 = V := Real.sq_sqrt hVpos.le
      have hsp : 0 < Real.sqrt V := Real.sqrt_pos.mpr hVpos
      have hl : Real.log (Real.sqrt V) ≤ Real.sqrt V := by
        linarith [Real.log_le_sub_one_of_pos hsp]
      calc Real.log V = Real.log (Real.sqrt V ^ 2) := by rw [hsq]
        _ = 2 * Real.log (Real.sqrt V) := by rw [Real.log_pow]; norm_num
        _ ≤ 2 * Real.sqrt V := by linarith
    have hsqrt_le : 4002 * Real.sqrt V ≤ V := by
      have hsq : Real.sqrt V ^ 2 = V := Real.sq_sqrt hVpos.le
      have h4002 : (4002 : ℝ) ≤ Real.sqrt V := by
        rw [Real.le_sqrt (by norm_num) hVpos.le]
        linarith
      nlinarith
    have h3 : zeroCount R0 ≤ (1 / 4 : ℝ) * (4000 * V) * (2 * Real.log V) + 6 := by
      have hlogR0_nn : 0 ≤ Real.log R0 := Real.log_nonneg (by linarith)
      have hm : R0 * Real.log R0 ≤ (4000 * V) * (2 * Real.log V) :=
        mul_le_mul hR0_le hlogR0_le hlogR0_nn (by linarith)
      linarith
    nlinarith
  have hu0_le : u0 ≤ Real.exp (V ^ 4) := by
    have hk_le' : (k : ℝ) ≤ (M : ℝ) ^ (Zpos R0).card := by exact_mod_cast hk_le
    have hu0_1 : u0 ≤ (V + 1) * (V ^ 2) ^ (Zpos R0).card := by
      dsimp [u0]
      calc (k : ℝ) * (V + 1) ≤ (M : ℝ) ^ (Zpos R0).card * (V + 1) := by gcongr
        _ ≤ (V ^ 2) ^ (Zpos R0).card * (V + 1) := by gcongr
        _ = (V + 1) * (V ^ 2) ^ (Zpos R0).card := by ring
    have hlog_lhs : Real.log ((V + 1) * (V ^ 2) ^ (Zpos R0).card) ≤ V ^ 4 := by
      rw [Real.log_mul (by linarith) (by positivity), Real.log_pow, Real.log_pow]
      push_cast
      have hl1 : Real.log (V + 1) ≤ V := by
        linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < V + 1)]
      have hl2 : Real.log V ≤ V := by linarith [Real.log_le_sub_one_of_pos hVpos]
      have hmul : ((Zpos R0).card : ℝ) * (2 * Real.log V) ≤ V ^ 2 * (2 * V) :=
        mul_le_mul hcard_le_Vsq (by linarith) (by positivity) (by positivity)
      have hV4_ge : V + V ^ 2 * (2 * V) ≤ V ^ 4 := by
        have hV2 : V ^ 2 ≥ 10 ^ 18 := by nlinarith
        have h1 : V ≤ V ^ 2 := by nlinarith
        have h2 : 3 * V ≤ V ^ 2 := by nlinarith
        nlinarith [sq_nonneg V]
      linarith
    calc u0 ≤ (V + 1) * (V ^ 2) ^ (Zpos R0).card := hu0_1
      _ = Real.exp (Real.log ((V + 1) * (V ^ 2) ^ (Zpos R0).card)) :=
          (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (V ^ 4) := Real.exp_le_exp.mpr hlog_lhs
  have hmain_pos : (1 / 80000 : ℝ) * Real.log V ≤
      ∑ ρ ∈ (Zpos R0).filter (fun ρ => 3 < ρ.im),
        (analyticOrderNatAt riemannZeta ρ : ℝ) * (Real.sin (ρ.im * δ) / ρ.im) *
          hatFT (ρ.im * h) := by
    have hsub : (Zpos V).filter (fun ρ => 3 < ρ.im) ⊆ (Zpos R0).filter (fun ρ => 3 < ρ.im) := by
      intro ρ hρ
      have h1 := Finset.mem_filter.mp hρ
      have hm := (mem_Zpos_iff (by linarith) ρ).mp h1.1
      rw [Finset.mem_filter, mem_Zpos_iff (by linarith)]
      exact ⟨⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1.trans (by linarith), hm.2.2.2.2⟩, h1.2⟩
    have hnn : ∀ ρ ∈ (Zpos R0).filter (fun ρ => 3 < ρ.im),
        0 ≤ (analyticOrderNatAt riemannZeta ρ : ℝ) * (Real.sin (ρ.im * δ) / ρ.im) *
          hatFT (ρ.im * h) := by
      intro ρ hρ
      have h1 := Finset.mem_filter.mp hρ
      have hm := (mem_Zpos_iff (by linarith) ρ).mp h1.1
      have hγδ_le : ρ.im * δ ≤ Real.pi := by
        dsimp [δ, R0] at hm ⊢
        calc ρ.im * (1 / (1000 * V)) ≤ (1000 * Real.pi * V) * (1 / (1000 * V)) := by
              gcongr; exact hm.2.2.2.1
          _ = Real.pi := by field_simp [hVpos.ne']
      have hsin_nn : 0 ≤ Real.sin (ρ.im * δ) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hm.2.2.1.le hδ0.le) hγδ_le
      have hhat_nn : 0 ≤ hatFT (ρ.im * h) := hatFT_nonneg _
      have him_nn : 0 ≤ ρ.im := hm.2.2.1.le
      positivity
    calc (1 / 80000 : ℝ) * Real.log V
        = (1 / (4000 * V)) * ((1 / 20 : ℝ) * V * Real.log V) := by field_simp [hVpos.ne']; ring
      _ ≤ (1 / (4000 * V)) * (zeroCount V - zeroCount 3) := by
          gcongr; exact zeroCount_lower_sub_three (by linarith)
      _ = (1 / (4000 * V)) *
            ∑ ρ ∈ (Zpos V).filter (fun ρ => 3 < ρ.im), (analyticOrderNatAt riemannZeta ρ : ℝ) := by
          congr 1
          have hfilt : (Zpos V).filter (fun ρ => ρ.im ≤ 3) = Zpos 3 := by
            ext ρ
            simp only [Finset.mem_filter, mem_Zpos_iff (by linarith : (3 : ℝ) ≤ V),
              mem_Zpos_iff (by norm_num : (3 : ℝ) ≤ 3)]
            exact ⟨fun ⟨⟨a, b, c, _, e⟩, hle⟩ => ⟨a, b, c, hle, e⟩,
              fun ⟨a, b, c, hle, e⟩ => ⟨⟨a, b, c, hle.trans (by linarith), e⟩, hle⟩⟩
          have hpart := (Finset.sum_filter_add_sum_filter_not (Zpos V) (fun ρ => ρ.im ≤ 3)
            (fun ρ => (analyticOrderNatAt riemannZeta ρ : ℝ))).symm
          rw [zeroCount_eq_sum, zeroCount_eq_sum, hpart, hfilt]
          have hnot : (Zpos V).filter (fun ρ => ¬ ρ.im ≤ 3) = (Zpos V).filter (fun ρ => 3 < ρ.im) := by
            ext ρ; simp [not_le]
          rw [hnot]; ring
      _ = ∑ ρ ∈ (Zpos V).filter (fun ρ => 3 < ρ.im),
            (analyticOrderNatAt riemannZeta ρ : ℝ) * (1 / (4000 * V)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ ρ ∈ (Zpos V).filter (fun ρ => 3 < ρ.im),
            (analyticOrderNatAt riemannZeta ρ : ℝ) * (Real.sin (ρ.im * δ) / ρ.im) *
              hatFT (ρ.im * h) := by
          refine Finset.sum_le_sum fun ρ hρ => ?_
          have h1 := Finset.mem_filter.mp hρ
          have hm := (mem_Zpos_iff (by linarith) ρ).mp h1.1
          have hγδ1 : ρ.im * δ ≤ 1 := by
            dsimp [δ]
            calc ρ.im * (1 / (1000 * V)) ≤ V * (1 / (1000 * V)) := by gcongr; exact hm.2.2.2.1
              _ = 1 / 1000 := by field_simp [hVpos.ne']
              _ ≤ 1 := by norm_num
          have hsin_lb : (1 / (2000 * V)) ≤ Real.sin (ρ.im * δ) / ρ.im := by
            have hs := half_mul_le_sin (mul_nonneg hm.2.2.1.le hδ0.le) hγδ1
            rw [le_div_iff₀ hm.2.2.1]
            dsimp [δ] at hs ⊢
            calc 1 / (2000 * V) * ρ.im = (ρ.im * (1 / (1000 * V))) / 2 := by ring
              _ ≤ Real.sin (ρ.im * (1 / (1000 * V))) := hs
          have hγh1 : ρ.im * h ≤ 1 := by
            dsimp [h]
            calc ρ.im * (1 / V) ≤ V * (1 / V) := by gcongr; exact hm.2.2.2.1
              _ = 1 := mul_one_div_cancel hVpos.ne'
          have hhat_lb : (1 / 2 : ℝ) ≤ hatFT (ρ.im * h) :=
            half_le_hatFT (mul_nonneg hm.2.2.1.le hh0.le) hγh1
          have hprod : (1 / (4000 * V)) ≤ (Real.sin (ρ.im * δ) / ρ.im) * hatFT (ρ.im * h) := by
            have hsin_nn : 0 ≤ Real.sin (ρ.im * δ) / ρ.im :=
              le_trans (by positivity) hsin_lb
            calc (1 / (4000 * V)) = (1 / (2000 * V)) * (1 / 2) := by ring
              _ ≤ (Real.sin (ρ.im * δ) / ρ.im) * hatFT (ρ.im * h) :=
                mul_le_mul hsin_lb hhat_lb (by norm_num) hsin_nn
          calc (analyticOrderNatAt riemannZeta ρ : ℝ) * (1 / (4000 * V))
              ≤ (analyticOrderNatAt riemannZeta ρ : ℝ) *
                  ((Real.sin (ρ.im * δ) / ρ.im) * hatFT (ρ.im * h)) := by gcongr
            _ = _ := by ring
      _ ≤ ∑ ρ ∈ (Zpos R0).filter (fun ρ => 3 < ρ.im),
            (analyticOrderNatAt riemannZeta ρ : ℝ) * (Real.sin (ρ.im * δ) / ρ.im) *
              hatFT (ρ.im * h) := Finset.sum_le_sum_of_subset_of_nonneg hsub fun ρ hρ _ => hnn ρ hρ
  have heval : ∀ (s : ℝ), (s = δ ∨ s = -δ) →
      let u := u0 + s
      let T := Real.exp u * V ^ 2
      |∑ ρ ∈ (Zpos T).filter (fun ρ => 3 < ρ.im),
          (analyticOrderNatAt riemannZeta ρ : ℝ) * (Real.sin (ρ.im * u) / ρ.im) * hatFT (ρ.im * h) -
        ∑ ρ ∈ (Zpos R0).filter (fun ρ => 3 < ρ.im),
          (analyticOrderNatAt riemannZeta ρ : ℝ) * (Real.sin (ρ.im * s) / ρ.im) * hatFT (ρ.im * h)| ≤
        (1 / 200000 : ℝ) * Real.log V := by
    intro s hs u T
    have hu_ge : V ≤ u := by
      rcases hs with rfl | rfl
      · dsimp [u]; linarith
      · have hδ1 : δ ≤ 1 := by dsimp [δ]; rw [div_le_one (by linarith)]; linarith
        dsimp [u]; linarith
    have hR0_le_T : R0 ≤ T := by
      have heu : 4000 ≤ Real.exp u := by
        have := Real.add_one_le_exp u; linarith
      dsimp [T]; nlinarith
    have hT3 : 3 ≤ T := by linarith
    have hsplit : ∑ ρ ∈ (Zpos T).filter (fun ρ => 3 < ρ.im),
        (analyticOrderNatAt riemannZeta ρ : ℝ) * (Real.sin (ρ.im * u) / ρ.im) * hatFT (ρ.im * h) =
        (∑ ρ ∈ (Zpos R0).filter (fun ρ => 3 < ρ.im),
          (analyticOrderNatAt riemannZeta ρ : ℝ) * (Real.sin (ρ.im * u) / ρ.im) * hatFT (ρ.im * h)) +
        (∑ ρ ∈ (Zpos T).filter (fun ρ => R0 < ρ.im),
          (analyticOrderNatAt riemannZeta ρ : ℝ) * (Real.sin (ρ.im * u) / ρ.im) * hatFT (ρ.im * h)) := by
      have hp := (Finset.sum_filter_add_sum_filter_not
        ((Zpos T).filter (fun ρ => 3 < ρ.im)) (fun ρ => ρ.im ≤ R0)
        (fun ρ => (analyticOrderNatAt riemannZeta ρ : ℝ) * (Real.sin (ρ.im * u) / ρ.im) *
          hatFT (ρ.im * h))).symm
      rw [hp]
      congr 1
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext ρ
        simp only [Finset.mem_filter, mem_Zpos_iff hT3, mem_Zpos_iff (by linarith : (3 : ℝ) ≤ R0)]
        exact ⟨fun ⟨⟨⟨a, b, c, _, e⟩, h3⟩, hle⟩ => ⟨⟨a, b, c, hle, e⟩, h3⟩,
          fun ⟨⟨a, b, c, hle, e⟩, h3⟩ => ⟨⟨⟨a, b, c, hle.trans hR0_le_T, e⟩, h3⟩, hle⟩⟩
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext ρ
        simp only [Finset.mem_filter, not_le]
        exact ⟨fun ⟨⟨h, _⟩, hgt⟩ => ⟨h, hgt⟩, fun ⟨h, hgt⟩ => ⟨⟨h, by linarith⟩, hgt⟩⟩
    rw [hsplit, add_sub_right_comm]
    have hphase : |∑ ρ ∈ (Zpos R0).filter (fun ρ => 3 < ρ.im),
          (analyticOrderNatAt riemannZeta ρ : ℝ) * (Real.sin (ρ.im * u) / ρ.im) * hatFT (ρ.im * h) -
        ∑ ρ ∈ (Zpos R0).filter (fun ρ => 3 < ρ.im),
          (analyticOrderNatAt riemannZeta ρ : ℝ) * (Real.sin (ρ.im * s) / ρ.im) * hatFT (ρ.im * h)| ≤
        (1 / 400000 : ℝ) * Real.log V := by
      rw [← Finset.sum_sub_distrib]
      calc |∑ ρ ∈ (Zpos R0).filter (fun ρ => 3 < ρ.im),
              ((analyticOrderNatAt riemannZeta ρ : ℝ) * (Real.sin (ρ.im * u) / ρ.im) *
                  hatFT (ρ.im * h) -
               (analyticOrderNatAt riemannZeta ρ : ℝ) * (Real.sin (ρ.im * s) / ρ.im) *
                  hatFT (ρ.im * h))|
          ≤ ∑ ρ ∈ (Zpos R0).filter (fun ρ => 3 < ρ.im),
              |(analyticOrderNatAt riemannZeta ρ : ℝ) * (Real.sin (ρ.im * u) / ρ.im) *
                  hatFT (ρ.im * h) -
               (analyticOrderNatAt riemannZeta ρ : ℝ) * (Real.sin (ρ.im * s) / ρ.im) *
                  hatFT (ρ.im * h)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ ρ ∈ (Zpos R0).filter (fun ρ => 3 < ρ.im),
              (2 * Real.pi / (M : ℝ)) * ((analyticOrderNatAt riemannZeta ρ : ℝ) / ρ.im) := by
            refine Finset.sum_le_sum fun ρ hρ => ?_
            have h1 := Finset.mem_filter.mp hρ
            have him0 : 0 < ρ.im := by linarith [h1.2]
            obtain ⟨m, hm⟩ := hdir ρ h1.1
            have hsin := abs_sin_shift_sub_le (s := s) hm
            rw [show (analyticOrderNatAt riemannZeta ρ : ℝ) * (Real.sin (ρ.im * u) / ρ.im) *
                hatFT (ρ.im * h) -
                (analyticOrderNatAt riemannZeta ρ : ℝ) * (Real.sin (ρ.im * s) / ρ.im) *
                hatFT (ρ.im * h) =
                (Real.sin (ρ.im * (u0 + s)) - Real.sin (ρ.im * s)) *
                  ((analyticOrderNatAt riemannZeta ρ : ℝ) / ρ.im) * hatFT (ρ.im * h) by
                dsimp [u]; ring]
            rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) him0.le),
              abs_of_nonneg (hatFT_nonneg _)]
            have hhat_nn : 0 ≤ hatFT (ρ.im * h) := hatFT_nonneg _
            have hhat1 : hatFT (ρ.im * h) ≤ 1 := hatFT_le_one _
            calc |Real.sin (ρ.im * (u0 + s)) - Real.sin (ρ.im * s)| *
                  ((analyticOrderNatAt riemannZeta ρ : ℝ) / ρ.im) * hatFT (ρ.im * h)
                ≤ (2 * Real.pi / (M : ℝ)) * ((analyticOrderNatAt riemannZeta ρ : ℝ) / ρ.im) *
                    hatFT (ρ.im * h) := by gcongr
              _ ≤ (2 * Real.pi / (M : ℝ)) * ((analyticOrderNatAt riemannZeta ρ : ℝ) / ρ.im) * 1 :=
                  mul_le_mul_of_nonneg_left hhat1 (by positivity)
              _ = (2 * Real.pi / (M : ℝ)) * ((analyticOrderNatAt riemannZeta ρ : ℝ) / ρ.im) := by ring
        _ = (2 * Real.pi / (M : ℝ)) *
              ∑ ρ ∈ (Zpos R0).filter (fun ρ => 3 < ρ.im),
                (analyticOrderNatAt riemannZeta ρ : ℝ) / ρ.im := (Finset.mul_sum _ _ _).symm
        _ ≤ (2 * Real.pi / ((2 * 10 ^ 8 : ℝ) * Real.log V)) * (12 * (Real.log R0) ^ 2) := by
            apply mul_le_mul
            · exact div_le_div_of_nonneg_left (by positivity) (by positivity) hM_ge
            · exact sum_inv_mid_le hR0_1000
            · exact Finset.sum_nonneg fun ρ hρ => by
                have := (Finset.mem_filter.mp hρ).2; positivity
            · positivity
        _ ≤ (8 / ((2 * 10 ^ 8 : ℝ) * Real.log V)) * (12 * (2 * Real.log V) ^ 2) := by
            have hlogR0_nn : 0 ≤ Real.log R0 := Real.log_nonneg (by linarith)
            have h2pi8 : 2 * Real.pi ≤ 8 := by linarith
            gcongr
        _ = (192 / (10 ^ 8 : ℝ)) * Real.log V := by
            field_simp [hlogV_pos.ne']; ring
        _ ≤ (1 / 400000 : ℝ) * Real.log V := by nlinarith
    have htail : |∑ ρ ∈ (Zpos T).filter (fun ρ => R0 < ρ.im),
          (analyticOrderNatAt riemannZeta ρ : ℝ) * (Real.sin (ρ.im * u) / ρ.im) *
            hatFT (ρ.im * h)| ≤ (1 / 400000 : ℝ) * Real.log V := by
      calc |∑ ρ ∈ (Zpos T).filter (fun ρ => R0 < ρ.im),
              (analyticOrderNatAt riemannZeta ρ : ℝ) * (Real.sin (ρ.im * u) / ρ.im) *
                hatFT (ρ.im * h)|
          ≤ ∑ ρ ∈ (Zpos T).filter (fun ρ => R0 < ρ.im),
              |(analyticOrderNatAt riemannZeta ρ : ℝ) * (Real.sin (ρ.im * u) / ρ.im) *
                hatFT (ρ.im * h)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ ρ ∈ (Zpos T).filter (fun ρ => R0 < ρ.im),
              (4 * V ^ 2) * ((analyticOrderNatAt riemannZeta ρ : ℝ) / ρ.im ^ 3) := by
            refine Finset.sum_le_sum fun ρ hρ => ?_
            have hgt : R0 < ρ.im := (Finset.mem_filter.mp hρ).2
            have him0 : 0 < ρ.im := by linarith
            rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_div,
              abs_of_pos him0, abs_of_nonneg (hatFT_nonneg _)]
            have hhat : hatFT (ρ.im * h) ≤ 4 * V ^ 2 / ρ.im ^ 2 := by
              have hne : ρ.im * h ≠ 0 := mul_ne_zero him0.ne' hh0.ne'
              have := hatFT_le_four_div_sq hne
              dsimp [h] at this ⊢
              simpa only [mul_one_div, div_pow, div_div_eq_mul_div] using this
            have hsin1 : |Real.sin (ρ.im * u)| ≤ 1 := Real.abs_sin_le_one _
            have hhat_nn : 0 ≤ hatFT (ρ.im * h) := hatFT_nonneg _
            calc (analyticOrderNatAt riemannZeta ρ : ℝ) * (|Real.sin (ρ.im * u)| / ρ.im) *
                  hatFT (ρ.im * h)
                ≤ (analyticOrderNatAt riemannZeta ρ : ℝ) * (1 / ρ.im) *
                  (4 * V ^ 2 / ρ.im ^ 2) := by gcongr
              _ = (4 * V ^ 2) * ((analyticOrderNatAt riemannZeta ρ : ℝ) / ρ.im ^ 3) := by ring
        _ = (4 * V ^ 2) * ∑ ρ ∈ (Zpos T).filter (fun ρ => R0 < ρ.im),
              (analyticOrderNatAt riemannZeta ρ : ℝ) / ρ.im ^ 3 := (Finset.mul_sum _ _ _).symm
        _ ≤ (4 * V ^ 2) * (2 * Real.log R0 / R0 ^ 2) := by
            gcongr; exact sum_inv_cube_tail_le hR0_1000 hR0_le_T
        _ ≤ (4 * V ^ 2) * (2 * (2 * Real.log V) / (3000 * V) ^ 2) := by
            have hlogR0_nn : 0 ≤ Real.log R0 := Real.log_nonneg (by linarith)
            gcongr
        _ = (16 / 9000000 : ℝ) * Real.log V := by
            field_simp [hVpos.ne']; ring
        _ ≤ (1 / 400000 : ℝ) * Real.log V := by nlinarith
    exact (abs_add_le _ _).trans (by linarith)
  have hC0_le : C0 ≤ (1 / 250000 : ℝ) * Real.log V := by
    have hlog := Real.log_le_log (Real.exp_pos _) hV2
    rw [Real.log_exp] at hlog
    linarith
  refine ⟨u0, by linarith, hu0_le, ?_, ?_⟩
  · have hu_ge : V ≤ u0 + (-δ) := by
      have hδ1 : δ ≤ 1 := by dsimp [δ]; rw [div_le_one (by linarith)]; linarith
      linarith
    have h1 := avgE_sine_approx hRH (V := V) (u := u0 + (-δ)) (by linarith) hu_ge
    have h2 := heval (-δ) (Or.inr rfl)
    have hflip : ∑ ρ ∈ (Zpos R0).filter (fun ρ => 3 < ρ.im),
          (analyticOrderNatAt riemannZeta ρ : ℝ) * (Real.sin (ρ.im * (-δ)) / ρ.im) *
            hatFT (ρ.im * h) =
        -(∑ ρ ∈ (Zpos R0).filter (fun ρ => 3 < ρ.im),
          (analyticOrderNatAt riemannZeta ρ : ℝ) * (Real.sin (ρ.im * δ) / ρ.im) *
            hatFT (ρ.im * h)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [mul_neg, Real.sin_neg]; ring
    rw [hflip] at h2
    have h1' := (abs_le.mp h1).1
    have h2' := (abs_le.mp h2).2
    rw [show u0 - δ = u0 + (-δ) by ring]
    linarith
  · have hu_ge : V ≤ u0 + δ := by linarith
    have h1 := avgE_sine_approx hRH (V := V) (u := u0 + δ) (by linarith) hu_ge
    have h2 := heval δ (Or.inl rfl)
    have h1' := (abs_le.mp h1).2
    have h2' := (abs_le.mp h2).1
    linarith

private lemma avgE_integrable_L {u h : ℝ} (hh : 0 < h) :
    IntervalIntegrable
      (fun v => ((psi (Real.exp v) - Real.exp v) / Real.exp (v / 2)) *
        ((1 / h) * (1 + (v - u) / h))) volume (u - h) u := by
  let M := ⌊Real.exp (u + h)⌋₊
  have hwL : Continuous (wL u h) := by unfold wL; fun_prop
  have hbase : IntervalIntegrable
      (fun v => (∑ n ∈ Finset.Icc 1 M,
          Λ n * ((if (n : ℝ) ≤ Real.exp v then (1 : ℝ) else 0) * Real.exp v * wL u h v)) -
        Real.exp (2 * v) * wL u h v) volume (u - h) u := by
    have hs : IntervalIntegrable
        (fun v => ∑ n ∈ Finset.Icc 1 M,
          Λ n * ((if (n : ℝ) ≤ Real.exp v then (1 : ℝ) else 0) * Real.exp v * wL u h v))
        volume (u - h) u := by
      have h0 := IntervalIntegrable.sum (Finset.Icc 1 M) fun n _ =>
        (indicator_exp_intervalIntegrable hwL (a := u - h) (b := u) (n := (n : ℝ))).const_mul (Λ n)
      convert h0 using 1
      funext v; simp only [Finset.sum_apply]
    exact hs.sub (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hwL).intervalIntegrable _ _)
  refine hbase.congr_ae ?_
  change ∀ᵐ v ∂volume.restrict (uIoc (u - h) u), _ = _
  rw [ae_restrict_iff' measurableSet_uIoc]
  refine ae_of_all _ fun v hv => ?_
  have hv' := Set.uIoc_subset_uIcc hv
  rw [Set.uIcc_of_le (by linarith)] at hv'
  have hpsi := psi_eq_sum_ite (x := Real.exp v) (M := M) (Real.exp_pos v).le
    (Nat.floor_mono (Real.exp_le_exp.mpr (by linarith [hv'.2])))
  rw [hpsi]
  unfold wL
  have he2 : Real.exp (2 * v) = Real.exp v * Real.exp v := by
    rw [← Real.exp_add]; congr 1; ring
  have he3 : Real.exp v * Real.exp (-(3 / 2 : ℝ) * v) = (Real.exp (v / 2))⁻¹ := by
    rw [← Real.exp_add, ← Real.exp_neg]; congr 1; ring
  have hsum_eq : (∑ n ∈ Finset.Icc 1 M,
      Λ n * ((if (n : ℝ) ≤ Real.exp v then (1 : ℝ) else 0) * Real.exp v *
        ((1 / h) * Real.exp (-(3 / 2 : ℝ) * v) * (1 + (v - u) / h)))) =
      (∑ n ∈ Finset.Icc 1 M, Λ n * (if (n : ℝ) ≤ Real.exp v then (1 : ℝ) else 0)) *
        (Real.exp v * Real.exp (-(3 / 2 : ℝ) * v)) * ((1 / h) * (1 + (v - u) / h)) := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => by ring
  rw [hsum_eq, he2]
  calc (∑ n ∈ Finset.Icc 1 M, Λ n * (if (n : ℝ) ≤ Real.exp v then (1 : ℝ) else 0)) *
        (Real.exp v * Real.exp (-(3 / 2 : ℝ) * v)) * ((1 / h) * (1 + (v - u) / h)) -
        Real.exp v * Real.exp v *
          ((1 / h) * Real.exp (-(3 / 2 : ℝ) * v) * (1 + (v - u) / h))
      = ((∑ n ∈ Finset.Icc 1 M, Λ n * (if (n : ℝ) ≤ Real.exp v then (1 : ℝ) else 0)) - Real.exp v) *
          (Real.exp v * Real.exp (-(3 / 2 : ℝ) * v)) * ((1 / h) * (1 + (v - u) / h)) := by ring
    _ = ((∑ n ∈ Finset.Icc 1 M, Λ n * (if (n : ℝ) ≤ Real.exp v then (1 : ℝ) else 0)) - Real.exp v) /
          Real.exp (v / 2) * ((1 / h) * (1 + (v - u) / h)) := by rw [he3]; ring

private lemma avgE_integrable_R {u h : ℝ} (hh : 0 < h) :
    IntervalIntegrable
      (fun v => ((psi (Real.exp v) - Real.exp v) / Real.exp (v / 2)) *
        ((1 / h) * (1 - (v - u) / h))) volume u (u + h) := by
  let M := ⌊Real.exp (u + h)⌋₊
  have hwR : Continuous (wR u h) := by unfold wR; fun_prop
  have hbase : IntervalIntegrable
      (fun v => (∑ n ∈ Finset.Icc 1 M,
          Λ n * ((if (n : ℝ) ≤ Real.exp v then (1 : ℝ) else 0) * Real.exp v * wR u h v)) -
        Real.exp (2 * v) * wR u h v) volume u (u + h) := by
    have hs : IntervalIntegrable
        (fun v => ∑ n ∈ Finset.Icc 1 M,
          Λ n * ((if (n : ℝ) ≤ Real.exp v then (1 : ℝ) else 0) * Real.exp v * wR u h v))
        volume u (u + h) := by
      have h0 := IntervalIntegrable.sum (Finset.Icc 1 M) fun n _ =>
        (indicator_exp_intervalIntegrable hwR (a := u) (b := u + h) (n := (n : ℝ))).const_mul (Λ n)
      convert h0 using 1
      funext v; simp only [Finset.sum_apply]
    exact hs.sub (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hwR).intervalIntegrable _ _)
  refine hbase.congr_ae ?_
  change ∀ᵐ v ∂volume.restrict (uIoc u (u + h)), _ = _
  rw [ae_restrict_iff' measurableSet_uIoc]
  refine ae_of_all _ fun v hv => ?_
  have hv' := Set.uIoc_subset_uIcc hv
  rw [Set.uIcc_of_le (by linarith)] at hv'
  have hpsi := psi_eq_sum_ite (x := Real.exp v) (M := M) (Real.exp_pos v).le
    (Nat.floor_mono (Real.exp_le_exp.mpr hv'.2))
  rw [hpsi]
  unfold wR
  have he2 : Real.exp (2 * v) = Real.exp v * Real.exp v := by
    rw [← Real.exp_add]; congr 1; ring
  have he3 : Real.exp v * Real.exp (-(3 / 2 : ℝ) * v) = (Real.exp (v / 2))⁻¹ := by
    rw [← Real.exp_add, ← Real.exp_neg]; congr 1; ring
  have hsum_eq : (∑ n ∈ Finset.Icc 1 M,
      Λ n * ((if (n : ℝ) ≤ Real.exp v then (1 : ℝ) else 0) * Real.exp v *
        ((1 / h) * Real.exp (-(3 / 2 : ℝ) * v) * (1 - (v - u) / h)))) =
      (∑ n ∈ Finset.Icc 1 M, Λ n * (if (n : ℝ) ≤ Real.exp v then (1 : ℝ) else 0)) *
        (Real.exp v * Real.exp (-(3 / 2 : ℝ) * v)) * ((1 / h) * (1 - (v - u) / h)) := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => by ring
  rw [hsum_eq, he2]
  calc (∑ n ∈ Finset.Icc 1 M, Λ n * (if (n : ℝ) ≤ Real.exp v then (1 : ℝ) else 0)) *
        (Real.exp v * Real.exp (-(3 / 2 : ℝ) * v)) * ((1 / h) * (1 - (v - u) / h)) -
        Real.exp v * Real.exp v *
          ((1 / h) * Real.exp (-(3 / 2 : ℝ) * v) * (1 - (v - u) / h))
      = ((∑ n ∈ Finset.Icc 1 M, Λ n * (if (n : ℝ) ≤ Real.exp v then (1 : ℝ) else 0)) - Real.exp v) *
          (Real.exp v * Real.exp (-(3 / 2 : ℝ) * v)) * ((1 / h) * (1 - (v - u) / h)) := by ring
    _ = ((∑ n ∈ Finset.Icc 1 M, Λ n * (if (n : ℝ) ≤ Real.exp v then (1 : ℝ) else 0)) - Real.exp v) /
          Real.exp (v / 2) * ((1 / h) * (1 - (v - u) / h)) := by rw [he3]; ring

private lemma hat_mass_L {u h : ℝ} (hh : 0 < h) :
    ∫ v in (u - h)..u, (1 / h) * (1 + (v - u) / h) = 1 / 2 := by
  have hd : ∀ v ∈ uIcc (u - h) u,
      HasDerivAt (fun x : ℝ => (1 / h) * (x + (x - u) ^ 2 / (2 * h)))
        ((1 / h) * (1 + (v - u) / h)) v := by
    intro v _
    have h1 : HasDerivAt (fun x : ℝ => (x - u) ^ 2 / (2 * h)) ((v - u) / h) v := by
      convert (((hasDerivAt_id' v).sub_const u).pow 2).div_const (2 * h) using 1
      norm_num; field_simp [hh.ne']
    exact ((hasDerivAt_id v).add h1).const_mul (1 / h)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun v : ℝ => (1 / h) * (1 + (v - u) / h)).intervalIntegrable _ _)]
  field_simp [hh.ne']; ring

private lemma hat_mass_R {u h : ℝ} (hh : 0 < h) :
    ∫ v in u..(u + h), (1 / h) * (1 - (v - u) / h) = 1 / 2 := by
  have hd : ∀ v ∈ uIcc u (u + h),
      HasDerivAt (fun x : ℝ => (1 / h) * (x - (x - u) ^ 2 / (2 * h)))
        ((1 / h) * (1 - (v - u) / h)) v := by
    intro v _
    have h1 : HasDerivAt (fun x : ℝ => (x - u) ^ 2 / (2 * h)) ((v - u) / h) v := by
      convert (((hasDerivAt_id' v).sub_const u).pow 2).div_const (2 * h) using 1
      norm_num; field_simp [hh.ne']
    exact ((hasDerivAt_id v).sub h1).const_mul (1 / h)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun v : ℝ => (1 / h) * (1 - (v - u) / h)).intervalIntegrable _ _)]
  field_simp [hh.ne']; ring

private lemma exists_pointwise_gt_of_avgE {u h B : ℝ} (hh : 0 < h) (havg : B < avgE u h) :
    ∃ v ∈ Set.Icc (u - h) (u + h),
      B < (psi (Real.exp v) - Real.exp v) / Real.exp (v / 2) := by
  by_contra hall
  push Not at hall
  have hL : (∫ v in (u - h)..u, ((psi (Real.exp v) - Real.exp v) / Real.exp (v / 2)) *
        ((1 / h) * (1 + (v - u) / h))) ≤
      ∫ v in (u - h)..u, B * ((1 / h) * (1 + (v - u) / h)) := by
    refine intervalIntegral.integral_mono_on (by linarith) (avgE_integrable_L hh)
      ((by fun_prop : Continuous fun v : ℝ => B * ((1 / h) * (1 + (v - u) / h))).intervalIntegrable _ _)
      fun v hv => ?_
    have hw_nn : 0 ≤ (1 / h) * (1 + (v - u) / h) := by
      have : -1 ≤ (v - u) / h := by rw [le_div_iff₀ hh]; linarith [hv.1]
      exact mul_nonneg (by positivity) (by linarith)
    exact mul_le_mul_of_nonneg_right (hall v ⟨hv.1, by linarith [hv.2]⟩) hw_nn
  have hR : (∫ v in u..(u + h), ((psi (Real.exp v) - Real.exp v) / Real.exp (v / 2)) *
        ((1 / h) * (1 - (v - u) / h))) ≤
      ∫ v in u..(u + h), B * ((1 / h) * (1 - (v - u) / h)) := by
    refine intervalIntegral.integral_mono_on (by linarith) (avgE_integrable_R hh)
      ((by fun_prop : Continuous fun v : ℝ => B * ((1 / h) * (1 - (v - u) / h))).intervalIntegrable _ _)
      fun v hv => ?_
    have hw_nn : 0 ≤ (1 / h) * (1 - (v - u) / h) := by
      have : (v - u) / h ≤ 1 := by rw [div_le_one hh]; linarith [hv.2]
      exact mul_nonneg (by positivity) (by linarith)
    exact mul_le_mul_of_nonneg_right (hall v ⟨by linarith [hv.1], hv.2⟩) hw_nn
  rw [intervalIntegral.integral_const_mul, hat_mass_L hh] at hL
  rw [intervalIntegral.integral_const_mul, hat_mass_R hh] at hR
  unfold avgE at havg
  linarith

private lemma exists_pointwise_lt_of_avgE {u h B : ℝ} (hh : 0 < h) (havg : avgE u h < B) :
    ∃ v ∈ Set.Icc (u - h) (u + h),
      (psi (Real.exp v) - Real.exp v) / Real.exp (v / 2) < B := by
  by_contra hall
  push Not at hall
  have hL : (∫ v in (u - h)..u, B * ((1 / h) * (1 + (v - u) / h))) ≤
      ∫ v in (u - h)..u, ((psi (Real.exp v) - Real.exp v) / Real.exp (v / 2)) *
        ((1 / h) * (1 + (v - u) / h)) := by
    refine intervalIntegral.integral_mono_on (by linarith)
      ((by fun_prop : Continuous fun v : ℝ => B * ((1 / h) * (1 + (v - u) / h))).intervalIntegrable _ _)
      (avgE_integrable_L hh) fun v hv => ?_
    have hw_nn : 0 ≤ (1 / h) * (1 + (v - u) / h) := by
      have : -1 ≤ (v - u) / h := by rw [le_div_iff₀ hh]; linarith [hv.1]
      exact mul_nonneg (by positivity) (by linarith)
    exact mul_le_mul_of_nonneg_right (hall v ⟨hv.1, by linarith [hv.2]⟩) hw_nn
  have hR : (∫ v in u..(u + h), B * ((1 / h) * (1 - (v - u) / h))) ≤
      ∫ v in u..(u + h), ((psi (Real.exp v) - Real.exp v) / Real.exp (v / 2)) *
        ((1 / h) * (1 - (v - u) / h)) := by
    refine intervalIntegral.integral_mono_on (by linarith)
      ((by fun_prop : Continuous fun v : ℝ => B * ((1 / h) * (1 - (v - u) / h))).intervalIntegrable _ _)
      (avgE_integrable_R hh) fun v hv => ?_
    have hw_nn : 0 ≤ (1 / h) * (1 - (v - u) / h) := by
      have : (v - u) / h ≤ 1 := by rw [div_le_one hh]; linarith [hv.2]
      exact mul_nonneg (by positivity) (by linarith)
    exact mul_le_mul_of_nonneg_right (hall v ⟨by linarith [hv.1], hv.2⟩) hw_nn
  rw [intervalIntegral.integral_const_mul, hat_mass_L hh] at hL
  rw [intervalIntegral.integral_const_mul, hat_mass_R hh] at hR
  unfold avgE at havg
  linarith

/-! ### Section 10: Final assembly of Littlewood's 1914 theorem -/

private lemma log_log_log_floor_exp_le {V v : ℝ} (hV : 10 ^ 9 ≤ V)
    (hv1 : 10 ≤ v) (hv2 : v ≤ Real.exp (V ^ 4) + 2) :
    Real.log (Real.log (Real.log (⌊Real.exp v⌋₊ : ℝ))) ≤ 5 * Real.log V := by
  have hev_ge : (100 : ℝ) ≤ Real.exp v := by
    have h1 : Real.exp 10 ≤ Real.exp v := Real.exp_le_exp.mpr hv1
    have h2 : (100 : ℝ) ≤ Real.exp 10 := by
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h10 : Real.exp 10 = (Real.exp 1) ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h10]
      calc (100 : ℝ) ≤ (2 : ℝ) ^ 10 := by norm_num
        _ ≤ (Real.exp 1) ^ 10 := by gcongr
    linarith
  have hN_ge : (99 : ℝ) ≤ (⌊Real.exp v⌋₊ : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.exp v)
    linarith
  have hN_le : (⌊Real.exp v⌋₊ : ℝ) ≤ Real.exp v := Nat.floor_le (Real.exp_pos v).le
  have hlogN_le : Real.log (⌊Real.exp v⌋₊ : ℝ) ≤ v := by
    calc Real.log (⌊Real.exp v⌋₊ : ℝ) ≤ Real.log (Real.exp v) :=
          Real.log_le_log (by linarith) hN_le
      _ = v := Real.log_exp v
  have hlogN_gt : (3 : ℝ) < Real.log (⌊Real.exp v⌋₊ : ℝ) := by
    have he3 : Real.exp 3 < 99 := by
      have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h3]
      calc (Real.exp 1) ^ 3 ≤ (3 : ℝ) ^ 3 := by gcongr
        _ < 99 := by norm_num
    calc (3 : ℝ) = Real.log (Real.exp 3) := (Real.log_exp 3).symm
      _ < Real.log (⌊Real.exp v⌋₊ : ℝ) := Real.log_lt_log (Real.exp_pos 3) (he3.trans_le hN_ge)
  have hllN_pos : 0 < Real.log (Real.log (⌊Real.exp v⌋₊ : ℝ)) :=
    Real.log_pos (by linarith)
  have hv_le_exp : v ≤ Real.exp (2 * V ^ 4) := by
    have h2le : (2 : ℝ) ≤ Real.exp (V ^ 4) := by
      have := Real.add_one_le_exp (V ^ 4)
      have hV4 : (1 : ℝ) ≤ V ^ 4 := one_le_pow₀ (by linarith)
      linarith
    have h2 : v ≤ 2 * Real.exp (V ^ 4) := by linarith
    have h2e : 2 * Real.exp (V ^ 4) ≤ Real.exp (V ^ 4) * Real.exp (V ^ 4) := by nlinarith
    rw [← Real.exp_add, show V ^ 4 + V ^ 4 = 2 * V ^ 4 by ring] at h2e
    exact h2.trans h2e
  have hllN_le : Real.log (Real.log (⌊Real.exp v⌋₊ : ℝ)) ≤ 2 * V ^ 4 := by
    calc Real.log (Real.log (⌊Real.exp v⌋₊ : ℝ)) ≤ Real.log v :=
          Real.log_le_log (by linarith) hlogN_le
      _ ≤ Real.log (Real.exp (2 * V ^ 4)) := Real.log_le_log (by linarith) hv_le_exp
      _ = 2 * V ^ 4 := Real.log_exp _
  calc Real.log (Real.log (Real.log (⌊Real.exp v⌋₊ : ℝ)))
      ≤ Real.log (2 * V ^ 4) := Real.log_le_log hllN_pos hllN_le
    _ = Real.log 2 + 4 * Real.log V := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
    _ ≤ 5 * Real.log V := by
        have : Real.log 2 ≤ Real.log V := Real.log_le_log (by norm_num) (by linarith)
        linarith

theorem proof_from_grh
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    (letI := Classical.propDecidable;
    ∃ c : ℝ, 0 < c ∧
      ∀ X : ℕ, 16 ≤ X →
        (∃ N1 : ℕ, X ≤ N1 ∧
          c * Real.sqrt (N1 : ℝ) * Real.log (Real.log (Real.log (N1 : ℝ))) ≤
            (Finset.sum (Finset.Icc 1 N1) (fun n => ArithmeticFunction.vonMangoldt n)) - (N1 : ℝ)) ∧
        (∃ N2 : ℕ, X ≤ N2 ∧
          (Finset.sum (Finset.Icc 1 N2) (fun n => ArithmeticFunction.vonMangoldt n)) - (N2 : ℝ) ≤
            -(c * Real.sqrt (N2 : ℝ) * Real.log (Real.log (Real.log (N2 : ℝ)))))) := by
  have hRH := rh_from_grh hGRH
  refine ⟨1 / 1000000, by norm_num, fun X hX => ?_⟩
  let V : ℝ := max (max (10 ^ 9 : ℝ) (Real.exp (250000 * C0))) (Real.log (X : ℝ) + 12)
  have hV1 : 10 ^ 9 ≤ V := (le_max_left _ _).trans (le_max_left _ _)
  have hV2 : Real.exp (250000 * C0) ≤ V := (le_max_right _ _).trans (le_max_left _ _)
  have hVX : Real.log (X : ℝ) + 12 ≤ V := le_max_right _ _
  have hVpos : 0 < V := by linarith
  let h : ℝ := 1 / V
  let δ : ℝ := 1 / (1000 * V)
  have hh0 : 0 < h := one_div_pos.mpr hVpos
  have hh1 : h ≤ 1 := by dsimp [h]; rw [div_le_one hVpos]; linarith
  have hδ0 : 0 < 1 / (1000 * V) := by positivity
  have hδ1 : 1 / (1000 * V) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  obtain ⟨u0, hu0_ge, hu0_le, hpos_avg, hneg_avg⟩ := exists_large_and_small_avgE hRH hV1 hV2
  have hlogV_nn : 0 ≤ Real.log V := Real.log_nonneg (by linarith)
  have hlogV_ge10 : (10 : ℝ) ≤ Real.log V := by
    have he10 : Real.exp 10 ≤ 10 ^ 9 := by
      have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have h10 : Real.exp 10 = (Real.exp 1) ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h10]
      calc (Real.exp 1) ^ 10 ≤ (3 : ℝ) ^ 10 := by gcongr
        _ ≤ 10 ^ 9 := by norm_num
    calc (10 : ℝ) = Real.log (Real.exp 10) := (Real.log_exp 10).symm
      _ ≤ Real.log V := Real.log_le_log (Real.exp_pos 10) (he10.trans hV1)
  have hXpos : (0 : ℝ) < (X : ℝ) := by
    have : 0 < X := Nat.lt_of_lt_of_le (by norm_num) hX
    exact_mod_cast this
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by
    have : 1 ≤ X := Nat.le_trans (by norm_num) hX
    exact_mod_cast this
  constructor
  · obtain ⟨v1, hv1, hgt⟩ := exists_pointwise_gt_of_avgE hh0 hpos_avg
    let x1 : ℝ := Real.exp v1
    let N1 : ℕ := ⌊x1⌋₊
    have hv1_ge : Real.log (X : ℝ) + 10 ≤ v1 := by linarith [hv1.1]
    have hv1_ge10 : 10 ≤ v1 := by linarith [hv1.1]
    have hv1_le : v1 ≤ Real.exp (V ^ 4) + 2 := by linarith [hv1.2]
    have hx1_ge : (X : ℝ) + 1 ≤ x1 := by
      have h1 : Real.exp (Real.log (X : ℝ) + 10) ≤ x1 := Real.exp_le_exp.mpr hv1_ge
      have he10 : (2 : ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp (10 : ℝ)]
      rw [Real.exp_add, Real.exp_log hXpos] at h1
      nlinarith
    have hXN1 : X ≤ N1 := by
      have : (X : ℝ) ≤ x1 := by linarith
      exact (Nat.le_floor_iff (Real.exp_pos v1).le).mpr this
    have hsqrt_eq : Real.exp (v1 / 2) = Real.sqrt x1 := by
      symm
      rw [Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos v1).le (Real.exp_pos _).le,
        ← Real.exp_add]
      congr 1; ring
    have hpsi_gt : (1 / 100000 : ℝ) * Real.log V * Real.sqrt x1 < psi x1 - x1 := by
      rw [← hsqrt_eq]
      exact (lt_div_iff₀ (Real.exp_pos _)).mp hgt
    have hN1_le_x1 : (N1 : ℝ) ≤ x1 := Nat.floor_le (Real.exp_pos v1).le
    have hsqrt_le : Real.sqrt (N1 : ℝ) ≤ Real.sqrt x1 := Real.sqrt_le_sqrt hN1_le_x1
    have hlll : Real.log (Real.log (Real.log (N1 : ℝ))) ≤ 5 * Real.log V :=
      log_log_log_floor_exp_le hV1 hv1_ge10 hv1_le
    refine ⟨N1, hXN1, ?_⟩
    have hpsi_eq : (Finset.sum (Finset.Icc 1 N1) (fun n => Λ n)) = psi x1 := rfl
    rw [hpsi_eq]
    have h1 : (1 / 1000000 : ℝ) * Real.sqrt (N1 : ℝ) *
        Real.log (Real.log (Real.log (N1 : ℝ))) ≤
        (1 / 100000 : ℝ) * Real.log V * Real.sqrt (N1 : ℝ) := by
      have hsqnn : 0 ≤ Real.sqrt (N1 : ℝ) := Real.sqrt_nonneg _
      have h5 : (1 / 1000000 : ℝ) * Real.log (Real.log (Real.log (N1 : ℝ))) ≤
          (1 / 100000 : ℝ) * Real.log V := by linarith
      calc (1 / 1000000 : ℝ) * Real.sqrt (N1 : ℝ) * Real.log (Real.log (Real.log (N1 : ℝ)))
          = Real.sqrt (N1 : ℝ) * ((1 / 1000000 : ℝ) * Real.log (Real.log (Real.log (N1 : ℝ)))) := by
            ring
        _ ≤ Real.sqrt (N1 : ℝ) * ((1 / 100000 : ℝ) * Real.log V) :=
            mul_le_mul_of_nonneg_left h5 hsqnn
        _ = (1 / 100000 : ℝ) * Real.log V * Real.sqrt (N1 : ℝ) := by ring
    have h2 : (1 / 100000 : ℝ) * Real.log V * Real.sqrt (N1 : ℝ) ≤
        (1 / 100000 : ℝ) * Real.log V * Real.sqrt x1 :=
      mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    linarith
  · obtain ⟨v2, hv2, hlt⟩ := exists_pointwise_lt_of_avgE hh0 hneg_avg
    let x2 : ℝ := Real.exp v2
    let N2 : ℕ := ⌊x2⌋₊
    have hv2_ge : Real.log (X : ℝ) + 10 ≤ v2 := by linarith [hv2.1]
    have hv2_ge10 : 10 ≤ v2 := by linarith [hv2.1]
    have hv2_ge_big : 1000000 ≤ v2 := by linarith [hv2.1]
    have hv2_le : v2 ≤ Real.exp (V ^ 4) + 2 := by linarith [hv2.2]
    have hx2_ge : (X : ℝ) + 1 ≤ x2 := by
      have h1 : Real.exp (Real.log (X : ℝ) + 10) ≤ x2 := Real.exp_le_exp.mpr hv2_ge
      have he10 : (2 : ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp (10 : ℝ)]
      rw [Real.exp_add, Real.exp_log hXpos] at h1
      nlinarith
    have hXN2 : X ≤ N2 := by
      have : (X : ℝ) ≤ x2 := by linarith
      exact (Nat.le_floor_iff (Real.exp_pos v2).le).mpr this
    have hsqrt_eq : Real.exp (v2 / 2) = Real.sqrt x2 := by
      symm
      rw [Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos v2).le (Real.exp_pos _).le,
        ← Real.exp_add]
      congr 1; ring
    have hpsi_lt : psi x2 - x2 < -((1 / 100000 : ℝ) * Real.log V) * Real.sqrt x2 := by
      rw [← hsqrt_eq]
      exact (div_lt_iff₀ (Real.exp_pos _)).mp hlt
    have hN2_le_x2 : (N2 : ℝ) ≤ x2 := Nat.floor_le (Real.exp_pos v2).le
    have hx2_lt_N2 : x2 < (N2 : ℝ) + 1 := Nat.lt_floor_add_one x2
    have hsqrt_le : Real.sqrt (N2 : ℝ) ≤ Real.sqrt x2 := Real.sqrt_le_sqrt hN2_le_x2
    have hsqrt_big : (10 ^ 6 : ℝ) ≤ Real.sqrt x2 := by
      rw [← hsqrt_eq]
      have := exp_quarter_sq_bound (u := v2) (by linarith)
      nlinarith
    have hlll : Real.log (Real.log (Real.log (N2 : ℝ))) ≤ 5 * Real.log V :=
      log_log_log_floor_exp_le hV1 hv2_ge10 hv2_le
    refine ⟨N2, hXN2, ?_⟩
    have hpsi_eq : (Finset.sum (Finset.Icc 1 N2) (fun n => Λ n)) = psi x2 := rfl
    rw [hpsi_eq]
    have h1_le : (1 : ℝ) ≤ (1 / 200000 : ℝ) * Real.log V * Real.sqrt x2 := by
      nlinarith
    have hneg1 : psi x2 - (N2 : ℝ) ≤ -((1 / 200000 : ℝ) * Real.log V * Real.sqrt (N2 : ℝ)) := by
      have hmul : (1 / 200000 : ℝ) * Real.log V * Real.sqrt (N2 : ℝ) ≤
          (1 / 200000 : ℝ) * Real.log V * Real.sqrt x2 :=
        mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      linarith
    have hneg2 : (1 / 1000000 : ℝ) * Real.sqrt (N2 : ℝ) *
        Real.log (Real.log (Real.log (N2 : ℝ))) ≤
        (1 / 200000 : ℝ) * Real.log V * Real.sqrt (N2 : ℝ) := by
      have hsqnn : 0 ≤ Real.sqrt (N2 : ℝ) := Real.sqrt_nonneg _
      have h5 : (1 / 1000000 : ℝ) * Real.log (Real.log (Real.log (N2 : ℝ))) ≤
          (1 / 200000 : ℝ) * Real.log V := by linarith
      calc (1 / 1000000 : ℝ) * Real.sqrt (N2 : ℝ) * Real.log (Real.log (Real.log (N2 : ℝ)))
          = Real.sqrt (N2 : ℝ) * ((1 / 1000000 : ℝ) * Real.log (Real.log (Real.log (N2 : ℝ)))) := by
            ring
        _ ≤ Real.sqrt (N2 : ℝ) * ((1 / 200000 : ℝ) * Real.log V) :=
            mul_le_mul_of_nonneg_left h5 hsqnn
        _ = (1 / 200000 : ℝ) * Real.log V * Real.sqrt (N2 : ℝ) := by ring
    linarith

end Conjectures.Goldbach.Littlewood1914PsiOscillationSignChanges
