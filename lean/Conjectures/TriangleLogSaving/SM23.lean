import Mathlib
import Conjectures.Goldbach.HardyLittlewood1918RiemannZetaSecondMoment

namespace SM23

/-- `G` is the branch of the logarithm of Gamma on the right half plane that is real at `1/4`. -/
def IsLogGamma (G : ℂ → ℂ) : Prop :=
  G (1/4) = (Real.log ‖Complex.Gamma (1/4)‖:ℂ) ∧
  ∀ w : ℂ, 0 < w.re → DifferentiableAt ℂ G w ∧ Complex.exp (G w) = Complex.Gamma w

noncomputable def th (G : ℂ → ℂ) : ℂ → ℂ :=
  fun z => (G (1/4+Complex.I*z/2)-G (1/4-Complex.I*z/2))/(2*Complex.I)
  - z*(Real.log Real.pi:ℂ)/2

noncomputable def Rr (K : ℕ) : ℂ → ℂ := fun z =>
  let y := z/(2*(Real.pi:ℂ))
  let p := y^(1/2:ℂ)-(K:ℂ)
  let C₀ := if p = 1/4 ∨ p = 3/4 then (1/2:ℂ) else
    Complex.cos (2*(Real.pi:ℂ)*(p^2-p-1/16))/Complex.cos (2*(Real.pi:ℂ)*p)
  (-1:ℂ)^(K-1)*y^(-1/4:ℂ)*C₀

noncomputable def Zf (G : ℂ → ℂ) : ℂ → ℂ :=
  fun z => Complex.exp (Complex.I*th G z)*riemannZeta (1/2+Complex.I*z)

noncomputable def Yf (G : ℂ → ℂ) (K : ℕ) : ℂ → ℂ := fun z => Rr K z +
  ∑ n ∈ Finset.Icc 1 K, 2*Complex.cos (th G z-z*(Real.log n:ℂ))/(Real.sqrt n:ℂ)

/-- Open neighbourhood of the window on which everything is analytic. -/
def Dom (K : ℕ) : Set ℂ :=
  {z | 2*Real.pi*(K:ℝ)^2 - 3 < z.re ∧ z.re < 2*Real.pi*((K:ℝ)+1)^2 + 3 ∧ |z.im| < 1/3}

end SM23

namespace SM23

open AnalyticNumberTheory.RiemannZeta

private theorem p0x_isOpen : IsOpen {w : ℂ | 0 < w.re} :=
  isOpen_lt continuous_const Complex.continuous_re

private theorem p0x_conj (G : ℂ → ℂ) (hG : IsLogGamma G) (w : ℂ) (hw : 0 < w.re) :
    G ((starRingEnd ℂ) w) = (starRingEnd ℂ) (G w) := by
  obtain ⟨h14, hH⟩ := hG
  let Gs : ℂ → ℂ := fun w => (starRingEnd ℂ) (G ((starRingEnd ℂ) w))
  let h : ℂ → ℂ := fun w => G w - Gs w
  have hGs : ∀ w : ℂ, 0 < w.re → DifferentiableAt ℂ Gs w := by
    intro w hw
    have h1 : DifferentiableAt ℂ G ((starRingEnd ℂ) w) := (hH _ (by simpa using hw)).1
    have h2 := h1.hasDerivAt.conj_conj
    rw [Complex.conj_conj] at h2
    exact h2.differentiableAt
  have hd : ∀ w : ℂ, 0 < w.re → DifferentiableAt ℂ h w := fun w hw => (hH w hw).1.sub (hGs w hw)
  have hexp : ∀ w : ℂ, 0 < w.re → Complex.exp (h w) = 1 := by
    intro w hw
    have h1 : Complex.exp (Gs w) = Complex.Gamma w := by
      show Complex.exp ((starRingEnd ℂ) (G ((starRingEnd ℂ) w))) = _
      rw [Complex.exp_conj, (hH _ (by simpa using hw)).2, Complex.Gamma_conj, Complex.conj_conj]
    show Complex.exp (G w - Gs w) = 1
    rw [Complex.exp_sub, h1, (hH w hw).2]
    exact div_self (Complex.Gamma_ne_zero_of_re_pos hw)
  have hderiv : ∀ w : ℂ, 0 < w.re → deriv h w = 0 := by
    intro w hw
    have h1 : HasDerivAt (fun x => Complex.exp (h x)) (Complex.exp (h w) * deriv h w) w :=
      (hd w hw).hasDerivAt.cexp
    have h2 : (fun x => Complex.exp (h x)) =ᶠ[nhds w] fun _ => (1:ℂ) := by
      filter_upwards [p0x_isOpen.mem_nhds hw] with x hx using hexp x hx
    have h3 : HasDerivAt (fun x => Complex.exp (h x)) 0 w :=
      (hasDerivAt_const w (1:ℂ)).congr_of_eventuallyEq h2
    have h4 := h1.unique h3
    rw [hexp w hw, one_mul] at h4
    exact h4
  have hconv : IsPreconnected {w : ℂ | 0 < w.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have hquarter : (0:ℝ) < ((1/4:ℂ)).re := by norm_num
  have hconst : h w = h (1/4) :=
    p0x_isOpen.is_const_of_deriv_eq_zero hconv
      (fun x hx => (hd x hx).differentiableWithinAt) (fun x hx => hderiv x hx) hw hquarter
  have hz : h (1/4) = 0 := by
    show G (1/4) - (starRingEnd ℂ) (G ((starRingEnd ℂ) (1/4))) = 0
    have : (starRingEnd ℂ) (1/4:ℂ) = 1/4 := by
      rw [map_div₀]; simp [Complex.conj_ofNat]
    rw [this, h14, Complex.conj_ofReal, sub_self]
  have h5 : G w - (starRingEnd ℂ) (G ((starRingEnd ℂ) w)) = 0 := by
    have := hconst; rw [hz] at this; exact this
  have h6 := congrArg (starRingEnd ℂ) (sub_eq_zero.mp h5)
  rw [Complex.conj_conj] at h6
  exact h6.symm

private theorem p0x_th_eq (G : ℂ → ℂ) (hG : IsLogGamma G) (u : ℝ) :
    th G (u:ℂ) = (((G (1/4+Complex.I*(u:ℂ)/2)).im - u*Real.log Real.pi/2 : ℝ) : ℂ) := by
  have hc : (1/4-Complex.I*(u:ℂ)/2) = (starRingEnd ℂ) (1/4+Complex.I*(u:ℂ)/2) := by
    apply Complex.ext <;> simp [Complex.conj_ofNat] <;> ring
  have hre : 0 < (1/4+Complex.I*(u:ℂ)/2).re := by simp
  have h1 := p0x_conj G hG _ hre
  simp only [th]
  rw [hc, h1]
  generalize G (1/4+Complex.I*(u:ℂ)/2) = a
  have h2 : a - (starRingEnd ℂ) a = 2*Complex.I*(a.im:ℂ) := by
    apply Complex.ext <;> simp; ring
  rw [h2]
  have hI : (2*Complex.I) ≠ 0 := by simp
  rw [mul_div_cancel_left₀ _ hI]
  push_cast; ring

theorem th_ofReal_im (G : ℂ → ℂ) (hG : IsLogGamma G) (u : ℝ) : (th G (u:ℂ)).im = 0 := by
  rw [p0x_th_eq G hG u, Complex.ofReal_im]

private theorem p0x_unit (a : ℂ) :
    Complex.exp a / ((‖Complex.exp a‖:ℝ):ℂ) = Complex.exp (Complex.I * (a.im:ℂ)) := by
  rw [Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_sub]
  congr 1
  apply Complex.ext <;> simp

theorem exp_I_th_ofReal (G : ℂ → ℂ) (hG : IsLogGamma G) (u : ℝ) :
    Complex.exp (Complex.I * th G (u:ℂ)) = hardyGammaUnit u := by
  have hre : 0 < (1/4+Complex.I*(u:ℂ)/2).re := by simp
  have hgam := (hG.2 _ hre).2
  have hpi : ((Real.pi:ℝ):ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hR : Complex.Gammaℝ (1/2+(u:ℂ)*Complex.I)
      = Complex.exp ((Real.log Real.pi:ℂ) * (-(1/2+(u:ℂ)*Complex.I)/2)
          + G (1/4+Complex.I*(u:ℂ)/2)) := by
    rw [Complex.Gammaℝ_def, Complex.exp_add, hgam, Complex.cpow_def_of_ne_zero hpi,
      Complex.ofReal_log Real.pi_pos.le]
    congr 2
    ring
  rw [hardyGammaUnit, hR, p0x_unit, p0x_th_eq G hG u]
  congr 2
  simp
  ring

theorem norm_exp_I_th (G : ℂ → ℂ) (hG : IsLogGamma G) (z : ℂ) (him : |z.im| < 1/2) :
    ‖Complex.exp (Complex.I * th G z)‖
      = Real.sqrt (‖Complex.Gamma (1/4+Complex.I*z/2)‖ / ‖Complex.Gamma (1/4-Complex.I*z/2)‖)
        * Real.pi ^ (z.im/2) := by
  obtain ⟨h1, h2⟩ := abs_lt.mp him
  have hre1 : 0 < (1/4+Complex.I*z/2).re := by simp; linarith
  have hre2 : 0 < (1/4-Complex.I*z/2).re := by simp; linarith
  rw [← (hG.2 _ hre1).2, ← (hG.2 _ hre2).2, Complex.norm_exp, Complex.norm_exp, Complex.norm_exp,
    ← Real.exp_sub, Real.sqrt_eq_rpow, ← Real.exp_mul, Real.rpow_def_of_pos Real.pi_pos,
    ← Real.exp_add]
  congr 1
  simp only [th]
  generalize G (1/4+Complex.I*z/2) = a
  generalize G (1/4-Complex.I*z/2) = b
  have : (a - b)/(2*Complex.I) = -Complex.I*(a-b)/2 := by
    field_simp; rw [Complex.I_sq]; ring
  rw [this]
  simp
  ring

end SM23

namespace SM23

open Complex Set in
private theorem p1x_upper (f : ℂ → ℂ) (u₀ ε M : ℝ) (hε : 0 < ε) (hεM : ε ≤ M)
    (hf : DifferentiableOn ℂ f {w : ℂ | |w.re - u₀| < 2 ∧ |w.im| < 1/3})
    (hM : ∀ w : ℂ, |w.re - u₀| ≤ 1 → |w.im| ≤ 1/4 → ‖f w‖ ≤ M)
    (hreal : ∀ u : ℝ, |u - u₀| ≤ 1 → ‖f (u:ℂ)‖ ≤ ε) :
    ∀ y : ℝ, 0 ≤ y → y ≤ 1/4 →
      ‖f ((u₀:ℂ) + (y:ℂ)*Complex.I)‖ ≤ ε * Real.exp (5*y*Real.log (M/ε)) := by
  intro y hy0 hy1
  have hMpos : 0 < M := lt_of_lt_of_le hε hεM
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log (M/ε) := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by
    rw [hL]; apply Real.log_nonneg; rw [le_div_iff₀ hε]; linarith
  have hMexp : M * Real.exp (-L) = ε := by
    rw [hL, Real.exp_neg, Real.exp_log (div_pos hMpos hε)]
    field_simp
  rw [← hL]
  let g : ℂ → ℂ := fun w => f w * Complex.exp
    (Complex.I * ((64*L/15 : ℝ):ℂ) * (w - u₀) - ((16*L/15 : ℝ):ℂ) * (w - u₀)^2)
  have hre : ∀ w : ℂ, (Complex.I * ((64*L/15 : ℝ):ℂ) * (w - u₀)
      - ((16*L/15 : ℝ):ℂ) * (w - u₀)^2).re
      = -(64*L/15) * w.im - (16*L/15) * ((w.re - u₀)^2 - w.im^2) := by
    intro w
    simp [pow_two]
  have hg : ∀ w : ℂ, ‖g w‖ = ‖f w‖ * Real.exp
      (-(64*L/15) * w.im - (16*L/15) * ((w.re - u₀)^2 - w.im^2)) := by
    intro w
    simp only [g, norm_mul, Complex.norm_exp, hre]
  have key1 : ∀ w : ℂ, ‖f w‖ ≤ ε →
      -(64*L/15) * w.im - (16*L/15) * ((w.re - u₀)^2 - w.im^2) ≤ 0 → ‖g w‖ ≤ ε := by
    intro w h1 h2
    rw [hg]
    calc ‖f w‖ * Real.exp _ ≤ ε * 1 :=
          mul_le_mul h1 (Real.exp_le_one_iff.mpr h2) (Real.exp_pos _).le hε.le
      _ = ε := mul_one _
  have key2 : ∀ w : ℂ, ‖f w‖ ≤ M →
      -(64*L/15) * w.im - (16*L/15) * ((w.re - u₀)^2 - w.im^2) ≤ -L → ‖g w‖ ≤ ε := by
    intro w h1 h2
    rw [hg]
    calc ‖f w‖ * Real.exp _ ≤ M * Real.exp (-L) :=
          mul_le_mul h1 (Real.exp_le_exp.mpr h2) (Real.exp_pos _).le hMpos.le
      _ = ε := hMexp
  let U : Set ℂ := Ioo (u₀ - 1) (u₀ + 1) ×ℂ Ioo (0:ℝ) (1/4)
  have hUb : Bornology.IsBounded U := (Metric.isBounded_Ioo _ _).reProdIm (Metric.isBounded_Ioo _ _)
  have hcl : closure U = Icc (u₀ - 1) (u₀ + 1) ×ℂ Icc (0:ℝ) (1/4) := by
    simp only [U]
    rw [closure_reProdIm, closure_Ioo (by linarith), closure_Ioo (by norm_num)]
  have hfr : frontier U = Icc (u₀ - 1) (u₀ + 1) ×ℂ {0, 1/4} ∪
      {u₀ - 1, u₀ + 1} ×ℂ Icc (0:ℝ) (1/4) := by
    simp only [U]
    have h1 : u₀ - 1 < u₀ + 1 := by linarith
    have h2 : (0:ℝ) < 1/4 := by norm_num
    rw [frontier_reProdIm, closure_Ioo h1.ne, closure_Ioo h2.ne,
      frontier_Ioo h1, frontier_Ioo h2]
  have hd : DiffContOnCl ℂ g U := by
    apply DifferentiableOn.diffContOnCl
    have : DifferentiableOn ℂ g {w : ℂ | |w.re - u₀| < 2 ∧ |w.im| < 1/3} := by
      apply hf.mul
      apply Differentiable.differentiableOn
      fun_prop
    apply this.mono
    rw [hcl]
    rintro w ⟨⟨h1, h2⟩, h3, h4⟩
    constructor
    · rw [abs_lt]; constructor <;> linarith
    · rw [abs_lt]; constructor <;> linarith
  have hC : ∀ z ∈ frontier U, ‖g z‖ ≤ ε := by
    intro z hz
    rw [hfr] at hz
    rcases hz with ⟨⟨h1, h2⟩, h3⟩ | ⟨h3, h1, h2⟩
    · have hab : |z.re - u₀| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      have hsq : (z.re - u₀)^2 ≤ 1 := by
        have := abs_le.mp hab; nlinarith
      rcases h3 with h3 | h3
      · have h3' : z.im = 0 := h3
        apply key1
        · have : z = ((z.re : ℝ) : ℂ) := by
            apply Complex.ext <;> simp [h3']
          rw [this]; exact hreal _ hab
        · rw [h3']; nlinarith [sq_nonneg (z.re - u₀)]
      · have h3' : z.im = 1/4 := h3
        apply key2
        · apply hM _ hab; rw [h3']; norm_num
        · rw [h3']; nlinarith [sq_nonneg (z.re - u₀)]
    · have hsq : (z.re - u₀)^2 = 1 := by
        rcases h3 with h3 | h3
        · have h3' : z.re = u₀ - 1 := h3
          rw [h3']; ring
        · have h3' : z.re = u₀ + 1 := h3
          rw [h3']; ring
      have hab : |z.re - u₀| ≤ 1 := by
        rw [← sq_le_one_iff_abs_le_one, hsq]
      apply key2
      · apply hM _ hab; rw [abs_le]; constructor <;> linarith
      · rw [hsq]; nlinarith [mul_nonneg hL0 h1, mul_nonneg hL0 (mul_nonneg h1 h1)]
  have hz : ((u₀:ℂ) + (y:ℂ)*Complex.I) ∈ closure U := by
    rw [hcl]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> linarith
  have hmain := Complex.norm_le_of_forall_mem_frontier_norm_le hUb hd hC hz
  rw [hg] at hmain
  have e1 : ((u₀:ℂ) + (y:ℂ)*Complex.I).re = u₀ := by simp
  have e2 : ((u₀:ℂ) + (y:ℂ)*Complex.I).im = y := by simp
  rw [e1, e2] at hmain
  have hEpos := Real.exp_pos (-(64*L/15) * y - (16*L/15) * ((u₀ - u₀)^2 - y^2))
  have h5 : ‖f ((u₀:ℂ) + (y:ℂ)*Complex.I)‖ ≤
      ε * Real.exp (-(-(64*L/15) * y - (16*L/15) * ((u₀ - u₀)^2 - y^2))) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ hEpos]
    exact hmain
  refine h5.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hε.le)
  nlinarith [mul_nonneg hL0 hy0, mul_nonneg hL0 (mul_nonneg hy0 hy0)]

theorem strip_bound (f : ℂ → ℂ) (u₀ ε M : ℝ) (hε : 0 < ε) (hεM : ε ≤ M)
    (hf : DifferentiableOn ℂ f {w : ℂ | |w.re - u₀| < 2 ∧ |w.im| < 1/3})
    (hM : ∀ w : ℂ, |w.re - u₀| ≤ 1 → |w.im| ≤ 1/4 → ‖f w‖ ≤ M)
    (hreal : ∀ u : ℝ, |u - u₀| ≤ 1 → ‖f (u:ℂ)‖ ≤ ε) :
    ∀ y : ℝ, |y| ≤ 1/4 → ‖f ((u₀:ℂ) + (y:ℂ)*Complex.I)‖ ≤ ε * Real.exp (5*(|y|)*Real.log (M/ε)) := by
  intro y hy
  rcases le_total 0 y with h0 | h0
  · rw [abs_of_nonneg h0] at hy ⊢
    exact p1x_upper f u₀ ε M hε hεM hf hM hreal y h0 hy
  · rw [abs_of_nonpos h0] at hy ⊢
    have hre : ∀ w : ℂ, (2*(u₀:ℂ) - w).re - u₀ = -(w.re - u₀) := by
      intro w; simp; ring
    have him : ∀ w : ℂ, (2*(u₀:ℂ) - w).im = -w.im := by
      intro w; simp
    have hf' : DifferentiableOn ℂ (fun w : ℂ => f (2*(u₀:ℂ) - w))
        {w : ℂ | |w.re - u₀| < 2 ∧ |w.im| < 1/3} := by
      apply hf.comp
      · apply Differentiable.differentiableOn; fun_prop
      · intro w hw
        show |(2*(u₀:ℂ) - w).re - u₀| < 2 ∧ |(2*(u₀:ℂ) - w).im| < 1/3
        rw [hre, him, abs_neg, abs_neg]; exact hw
    have hM' : ∀ w : ℂ, |w.re - u₀| ≤ 1 → |w.im| ≤ 1/4 → ‖f (2*(u₀:ℂ) - w)‖ ≤ M := by
      intro w h1 h2
      apply hM
      · rw [hre, abs_neg]; exact h1
      · rw [him, abs_neg]; exact h2
    have hreal' : ∀ u : ℝ, |u - u₀| ≤ 1 → ‖f (2*(u₀:ℂ) - (u:ℂ))‖ ≤ ε := by
      intro u hu
      have : 2*(u₀:ℂ) - (u:ℂ) = ((2*u₀ - u : ℝ) : ℂ) := by push_cast; ring
      rw [this]
      apply hreal
      rw [show 2*u₀ - u - u₀ = -(u - u₀) by ring, abs_neg]; exact hu
    have := p1x_upper (fun w : ℂ => f (2*(u₀:ℂ) - w)) u₀ ε M hε hεM hf' hM' hreal'
      (-y) (by linarith) hy
    have e : 2*(u₀:ℂ) - ((u₀:ℂ) + ((-y : ℝ):ℂ)*Complex.I) = (u₀:ℂ) + (y:ℂ)*Complex.I := by
      push_cast; ring
    simp only [e] at this
    exact this

end SM23

namespace SM23

/-- Bounds for the principal square root of a complex number in the right half plane. -/
theorem re_cpow_half_bounds (y : ℂ) (hy : 0 < y.re) :
    Real.sqrt y.re ≤ (y^(1/2:ℂ)).re ∧ (y^(1/2:ℂ)).re ≤ Real.sqrt ‖y‖ ∧
    |(y^(1/2:ℂ)).im| ≤ |y.im| / (2*Real.sqrt y.re) := by
  have hy0 : y ≠ 0 := by
    intro h; rw [h] at hy; simp at hy
  have hsq : (y^(1/2:ℂ))^2 = y := by
    have h := Complex.cpow_nat_inv_pow y (n := 2) (by norm_num)
    have e : (1/2:ℂ) = (((2:ℕ):ℂ))⁻¹ := by norm_num
    rw [e]; exact h
  have hpos : 0 < (y^(1/2:ℂ)).re := by
    rw [Complex.cpow_def_of_ne_zero hy0, Complex.exp_re]
    apply mul_pos (Real.exp_pos _)
    have harg : |Complex.arg y| < Real.pi/2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hy)
    have him : (Complex.log y * (1/2:ℂ)).im = Complex.arg y / 2 := by
      simp [Complex.log_im]
      ring
    rw [him]
    rw [abs_lt] at harg
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [Real.pi_pos]
  generalize y^(1/2:ℂ) = s at hsq hpos
  have hre : s.re^2 - s.im^2 = y.re := by
    rw [← hsq]; simp [pow_two]
  have him : 2*s.re*s.im = y.im := by
    rw [← hsq]; simp [pow_two]; ring
  have hnorm : ‖s‖^2 = ‖y‖ := by rw [← hsq, norm_pow]
  have h1 : Real.sqrt y.re ≤ s.re := by
    have : Real.sqrt y.re ≤ Real.sqrt (s.re^2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg s.im])
    rwa [Real.sqrt_sq hpos.le] at this
  refine ⟨h1, ?_, ?_⟩
  · apply Real.le_sqrt_of_sq_le
    rw [← hnorm]
    have := Complex.abs_re_le_norm s
    rw [abs_of_pos hpos] at this
    exact pow_le_pow_left₀ hpos.le this 2
  · have hs : 0 < Real.sqrt y.re := Real.sqrt_pos.2 hy
    rw [le_div_iff₀ (by positivity)]
    rw [← him, abs_mul, abs_mul, abs_of_pos hpos, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    nlinarith [abs_nonneg s.im]

theorem p_mem_strip (K : ℕ) (hK : 1000 ≤ K) (z : ℂ) (hz : z ∈ Dom K) :
    let p := (z/(2*(Real.pi:ℂ)))^(1/2:ℂ) - (K:ℂ);
    (-1/8 < p.re ∧ p.re < 9/8 ∧ |p.im| ≤ 1/100) := by
  intro p
  obtain ⟨hz1, hz2, hz3⟩ := hz
  have hK' : (1000:ℝ) ≤ (K:ℝ) := by exact_mod_cast hK
  have hpi := Real.pi_gt_three
  have hpi0 : (0:ℝ) < 2*Real.pi := by positivity
  have hyc : z/(2*(Real.pi:ℂ)) = z * (((2*Real.pi)⁻¹ : ℝ) : ℂ) := by
    push_cast; rw [div_eq_mul_inv]
  have hyre : (z/(2*(Real.pi:ℂ))).re = z.re/(2*Real.pi) := by
    rw [hyc, Complex.re_mul_ofReal, div_eq_mul_inv]
  have hyim : (z/(2*(Real.pi:ℂ))).im = z.im/(2*Real.pi) := by
    rw [hyc, Complex.im_mul_ofReal, div_eq_mul_inv]
  have hp_re : p.re = ((z/(2*(Real.pi:ℂ)))^(1/2:ℂ)).re - K := by simp [p]
  have hp_im : p.im = ((z/(2*(Real.pi:ℂ)))^(1/2:ℂ)).im := by simp [p]
  generalize z/(2*(Real.pi:ℂ)) = y at *
  have hy1 : (K:ℝ)^2 - 1/2 < y.re := by
    rw [hyre, lt_div_iff₀ hpi0]; nlinarith
  have hy2 : y.re < ((K:ℝ)+1)^2 + 1/2 := by
    rw [hyre, div_lt_iff₀ hpi0]; nlinarith
  have hy3 : |y.im| < 1/18 := by
    rw [hyim, abs_div, abs_of_pos hpi0, div_lt_iff₀ hpi0]; nlinarith
  have hy0 : 0 < y.re := by nlinarith
  obtain ⟨b1, b2, b3⟩ := re_cpow_half_bounds y hy0
  have hs1 : (K:ℝ) - 1/8 < Real.sqrt y.re := by
    apply Real.lt_sqrt_of_sq_lt; nlinarith
  have hs2 : Real.sqrt ‖y‖ < (K:ℝ) + 1 + 1/8 := by
    rw [Real.sqrt_lt' (by linarith)]
    have : ‖y‖ ≤ |y.re| + |y.im| := Complex.norm_le_abs_re_add_abs_im y
    rw [abs_of_pos hy0] at this
    nlinarith
  rw [hp_re, hp_im]
  refine ⟨by linarith, by linarith, ?_⟩
  refine b3.trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith [abs_nonneg y.im]

/-- The first Riemann--Siegel correction coefficient, with removable singularities patched. -/
noncomputable def Psi (p : ℂ) : ℂ :=
  if p = 1/4 ∨ p = 3/4 then (1/2:ℂ) else
    Complex.cos (2*(Real.pi:ℂ)*(p^2-p-1/16))/Complex.cos (2*(Real.pi:ℂ)*p)

theorem Rr_eq (K : ℕ) (z : ℂ) :
    Rr K z = (-1:ℂ)^(K-1) * (z/(2*(Real.pi:ℂ)))^(-1/4:ℂ) *
      Psi ((z/(2*(Real.pi:ℂ)))^(1/2:ℂ) - (K:ℂ)) := rfl

private noncomputable def p2xN (p : ℂ) : ℂ := Complex.cos (2*(Real.pi:ℂ)*(p^2-p-1/16))
private noncomputable def p2xD (p : ℂ) : ℂ := Complex.cos (2*(Real.pi:ℂ)*p)

private lemma p2x_hasDerivAt_N (p : ℂ) :
    HasDerivAt p2xN (-Complex.sin (2*(Real.pi:ℂ)*(p^2-p-1/16)) * (2*(Real.pi:ℂ)*(2*p-1))) p := by
  have h := ((((hasDerivAt_pow 2 p).sub (hasDerivAt_id p)).sub_const (1/16)).const_mul
    (2*(Real.pi:ℂ))).ccos
  convert h using 2
  · simp [p2xN]
  · simp
  · simp

private lemma p2x_hasDerivAt_D (p : ℂ) :
    HasDerivAt p2xD (-Complex.sin (2*(Real.pi:ℂ)*p) * (2*(Real.pi:ℂ))) p := by
  have h := ((hasDerivAt_id p).const_mul (2*(Real.pi:ℂ))).ccos
  convert h using 2
  · simp [p2xD]
  · simp
  · simp

private lemma p2x_analytic_N (p : ℂ) : AnalyticAt ℂ p2xN p :=
  Differentiable.analyticAt (fun q => (p2x_hasDerivAt_N q).differentiableAt) p

private lemma p2x_analytic_D (p : ℂ) : AnalyticAt ℂ p2xD p :=
  Differentiable.analyticAt (fun q => (p2x_hasDerivAt_D q).differentiableAt) p

private lemma p2x_zero (p : ℂ) (h1 : -1/4 < p.re) (h2 : p.re < 5/4)
    (h : Complex.cos (2*(Real.pi:ℂ)*p) = 0) : p = 1/4 ∨ p = 3/4 := by
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.1 h
  have hpi : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hp : p = (((2*(k:ℝ)+1)/4 : ℝ) : ℂ) := by
    push_cast
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hpi)
    rw [hk]; ring
  rw [hp, Complex.ofReal_re] at h1 h2
  have k1 : (-1:ℝ) < (k:ℝ) := by linarith
  have k2 : (k:ℝ) < 2 := by linarith
  have k1' : -1 < k := by exact_mod_cast k1
  have k2' : k < 2 := by exact_mod_cast k2
  have : k = 0 ∨ k = 1 := by omega
  rcases this with rfl | rfl
  · left; rw [hp]; push_cast; norm_num
  · right; rw [hp]; push_cast; norm_num

private lemma p2x_special (p₀ : ℂ) (hsp : p₀ = 1/4 ∨ p₀ = 3/4)
    (hfar : ∀ p : ℂ, dist p p₀ < 1/2 → p ≠ p₀ → ¬ (p = 1/4 ∨ p = 3/4))
    (hN0 : p2xN p₀ = 0) (hD0 : p2xD p₀ = 0)
    (hD' : deriv p2xD p₀ ≠ 0) (hr : deriv p2xN p₀ / deriv p2xD p₀ = 1/2) :
    AnalyticAt ℂ Psi p₀ := by
  have han : AnalyticAt ℂ (fun p => dslope p2xN p₀ p / dslope p2xD p₀ p) p₀ := by
    apply AnalyticAt.div ((p2x_analytic_N p₀).dslope p₀) ((p2x_analytic_D p₀).dslope p₀)
    rw [dslope_same]; exact hD'
  refine han.congr ?_
  filter_upwards [Metric.ball_mem_nhds p₀ (by norm_num : (0:ℝ) < 1/2)] with p hp
  rw [Metric.mem_ball] at hp
  by_cases hpp : p = p₀
  · rw [hpp, dslope_same, dslope_same, hr, Psi, ite_eq_left hsp]
  · have hns := hfar p hp hpp
    rw [Psi, ite_eq_right hns, dslope_of_ne _ hpp, dslope_of_ne _ hpp, slope_def_field, slope_def_field,
      hN0, hD0, sub_zero, sub_zero]
    exact div_div_div_cancel_right₀ (sub_ne_zero.2 hpp) _ _

private lemma p2x_arg1 : 2*(Real.pi:ℂ)*((1/4:ℂ)^2-1/4-1/16) = -((Real.pi:ℂ)/2) := by ring
private lemma p2x_arg2 : 2*(Real.pi:ℂ)*((3/4:ℂ)^2-3/4-1/16) = -((Real.pi:ℂ)/2) := by ring
private lemma p2x_arg3 : 2*(Real.pi:ℂ)*(1/4:ℂ) = (Real.pi:ℂ)/2 := by ring
private lemma p2x_arg4 : 2*(Real.pi:ℂ)*(3/4:ℂ) = (Real.pi:ℂ)/2 + (Real.pi:ℂ) := by ring

theorem analyticAt_Psi (p : ℂ) (h1 : -1/4 < p.re) (h2 : p.re < 5/4) : AnalyticAt ℂ Psi p := by
  have hpi : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  by_cases hsp : p = 1/4 ∨ p = 3/4
  · rcases hsp with rfl | rfl
    · apply p2x_special _ (Or.inl rfl)
      · intro p hp hne hs
        rcases hs with rfl | rfl
        · exact hne rfl
        · rw [Complex.dist_eq] at hp; norm_num at hp
      · simp only [p2xN]; rw [p2x_arg1, Complex.cos_neg, Complex.cos_pi_div_two]
      · simp only [p2xD]; rw [p2x_arg3, Complex.cos_pi_div_two]
      · rw [(p2x_hasDerivAt_D _).deriv, p2x_arg3, Complex.sin_pi_div_two]
        simp
      · rw [(p2x_hasDerivAt_D _).deriv, (p2x_hasDerivAt_N _).deriv, p2x_arg3, p2x_arg1,
          Complex.sin_neg, Complex.sin_pi_div_two]
        field_simp; norm_num
    · apply p2x_special _ (Or.inr rfl)
      · intro p hp hne hs
        rcases hs with rfl | rfl
        · rw [Complex.dist_eq] at hp; norm_num at hp
        · exact hne rfl
      · simp only [p2xN]; rw [p2x_arg2, Complex.cos_neg, Complex.cos_pi_div_two]
      · simp only [p2xD]; rw [p2x_arg4, Complex.cos_add_pi, Complex.cos_pi_div_two, neg_zero]
      · rw [(p2x_hasDerivAt_D _).deriv, p2x_arg4, Complex.sin_add_pi, Complex.sin_pi_div_two]
        simp
      · rw [(p2x_hasDerivAt_D _).deriv, (p2x_hasDerivAt_N _).deriv, p2x_arg4, p2x_arg2,
          Complex.sin_neg, Complex.sin_add_pi, Complex.sin_pi_div_two]
        field_simp; norm_num
  · have hD : p2xD p ≠ 0 := fun h => hsp (p2x_zero p h1 h2 h)
    have han : AnalyticAt ℂ (fun q => p2xN q / p2xD q) p :=
      (p2x_analytic_N p).div (p2x_analytic_D p) hD
    refine han.congr ?_
    push Not at hsp
    have e1 : ∀ᶠ q in nhds p, q ≠ 1/4 := (continuous_id.continuousAt).eventually_ne hsp.1
    have e2 : ∀ᶠ q in nhds p, q ≠ 3/4 := (continuous_id.continuousAt).eventually_ne hsp.2
    filter_upwards [e1, e2] with q hq1 hq2
    rw [Psi, ite_eq_right (by push Not; exact ⟨hq1, hq2⟩)]
    rfl

private lemma p2x_comp {g f : ℂ → ℂ} {z : ℂ} (hg : AnalyticAt ℂ g (f z)) (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (fun w => g (f w)) z := hg.comp hf

private lemma p2x_analytic_G (G : ℂ → ℂ) (hG : IsLogGamma G) (w : ℂ) (hw : 0 < w.re) :
    AnalyticAt ℂ G w := by
  have hd : DifferentiableOn ℂ G {w : ℂ | 0 < w.re} :=
    fun v hv => (hG.2 v hv).1.differentiableWithinAt
  exact hd.analyticAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw)

private lemma p2x_analytic_th (G : ℂ → ℂ) (hG : IsLogGamma G) (z : ℂ) (him : |z.im| < 1/2) :
    AnalyticAt ℂ (th G) z := by
  rw [abs_lt] at him
  have a1 : AnalyticAt ℂ (fun z : ℂ => G (1/4+Complex.I*z/2)) z := by
    refine p2x_comp (g := G) (f := fun z : ℂ => 1/4+Complex.I*z/2) ?_ ?_
    · apply p2x_analytic_G G hG
      simp; linarith
    · fun_prop
  have a2 : AnalyticAt ℂ (fun z : ℂ => G (1/4-Complex.I*z/2)) z := by
    refine p2x_comp (g := G) (f := fun z : ℂ => 1/4-Complex.I*z/2) ?_ ?_
    · apply p2x_analytic_G G hG
      simp; linarith
    · fun_prop
  unfold th
  exact ((a1.sub a2).div_const).sub ((analyticAt_id.mul analyticAt_const).div_const)

theorem analyticAt_Zf (G : ℂ → ℂ) (hG : IsLogGamma G) (z : ℂ) (hre : 0 < z.re) (him : |z.im| < 1/2) :
    AnalyticAt ℂ (Zf G) z := by
  have hth := p2x_analytic_th G hG z him
  have hz : AnalyticAt ℂ (fun z : ℂ => riemannZeta (1/2+Complex.I*z)) z := by
    refine p2x_comp (g := riemannZeta) (f := fun z : ℂ => 1/2+Complex.I*z) ?_ ?_
    · have hd : DifferentiableOn ℂ riemannZeta {s : ℂ | s ≠ 1} :=
        fun s hs => (differentiableAt_riemannZeta hs).differentiableWithinAt
      apply hd.analyticAt
      apply isOpen_ne.mem_nhds
      intro h
      have := congrArg Complex.im h
      simp at this
      linarith
    · fun_prop
  unfold Zf
  exact ((analyticAt_const.mul hth).cexp').mul hz

private lemma p2x_analytic_ccos {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (fun w => Complex.cos (f w)) z :=
  p2x_comp (g := Complex.cos) (Differentiable.analyticAt Complex.differentiable_cos (f z)) hf

theorem analyticAt_Rr (K : ℕ) (hK : 1000 ≤ K) (z : ℂ) (hz : z ∈ Dom K) :
    AnalyticAt ℂ (Rr K) z := by
  have hp := p_mem_strip K hK z hz
  simp only at hp
  have hK' : (1000:ℝ) ≤ (K:ℝ) := by exact_mod_cast hK
  have hyre : 0 < (z/(2*(Real.pi:ℂ))).re := by
    have hyc : z/(2*(Real.pi:ℂ)) = z * (((2*Real.pi)⁻¹ : ℝ) : ℂ) := by
      push_cast; rw [div_eq_mul_inv]
    rw [hyc, Complex.re_mul_ofReal]
    have : 0 < z.re := by nlinarith [hz.1, Real.pi_gt_three]
    positivity
  have hslit : z/(2*(Real.pi:ℂ)) ∈ Complex.slitPlane := Or.inl hyre
  have hy : AnalyticAt ℂ (fun z : ℂ => z/(2*(Real.pi:ℂ))) z := analyticAt_id.div_const
  have h1 : AnalyticAt ℂ (fun z : ℂ => (z/(2*(Real.pi:ℂ)))^(-1/4:ℂ)) z :=
    hy.cpow analyticAt_const hslit
  have h2 : AnalyticAt ℂ (fun z : ℂ => (z/(2*(Real.pi:ℂ)))^(1/2:ℂ) - (K:ℂ)) z :=
    (hy.cpow analyticAt_const hslit).sub analyticAt_const
  have h3 : AnalyticAt ℂ (fun z : ℂ => Psi ((z/(2*(Real.pi:ℂ)))^(1/2:ℂ) - (K:ℂ))) z :=
    p2x_comp (g := Psi) (analyticAt_Psi _ (by linarith [hp.1]) (by linarith [hp.2.1])) h2
  have : Rr K = fun z : ℂ => (-1:ℂ)^(K-1) * (z/(2*(Real.pi:ℂ)))^(-1/4:ℂ) *
      Psi ((z/(2*(Real.pi:ℂ)))^(1/2:ℂ) - (K:ℂ)) := funext (Rr_eq K)
  rw [this]
  exact (analyticAt_const.mul h1).mul h3

theorem analyticAt_Yf (G : ℂ → ℂ) (hG : IsLogGamma G) (K : ℕ) (hK : 1000 ≤ K) (z : ℂ) (hz : z ∈ Dom K) :
    AnalyticAt ℂ (Yf G K) z := by
  have him : |z.im| < 1/2 := by linarith [hz.2.2]
  have hth := p2x_analytic_th G hG z him
  unfold Yf
  apply (analyticAt_Rr K hK z hz).add
  apply Finset.analyticAt_fun_sum
  intro n _
  exact ((analyticAt_const.mul
    (p2x_analytic_ccos (hth.sub (analyticAt_id.mul analyticAt_const)))).div_const)

end SM23

namespace SM23

/-- Range of the real part on `Dom K`. -/
private theorem p3x_range (K : ℕ) (hK : 1000 ≤ K) (z : ℂ) (hz : z ∈ Dom K) :
    2 * Real.pi ≤ z.re ∧ z.re ≤ 8 * (K:ℝ)^2 ∧ |z.im| < 1/3 := by
  obtain ⟨h1, h2, h3⟩ := hz
  have hKr : (1000:ℝ) ≤ K := by exact_mod_cast hK
  have hp1 := Real.pi_gt_three
  have hp2 := Real.pi_lt_d2
  refine ⟨?_, ?_, h3⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr hp1.le) (sub_nonneg.mpr hKr)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hp2.le) (sq_nonneg ((K:ℝ)+1))]

private theorem p3x_exp_sq (G : ℂ → ℂ) (hG : IsLogGamma G) (z : ℂ) (hy : |z.im| < 1/3) :
    Complex.exp (Complex.I * th G z) ^ 2 =
      Complex.Gamma (1/4+Complex.I*z/2) / Complex.Gamma (1/4-Complex.I*z/2) *
        Complex.exp (-(Complex.I*z*(Real.log Real.pi:ℂ))) ∧
    Complex.exp (-(Complex.I * th G z)) ^ 2 =
      Complex.Gamma (1/4-Complex.I*z/2) / Complex.Gamma (1/4+Complex.I*z/2) *
        Complex.exp (Complex.I*z*(Real.log Real.pi:ℂ)) := by
  have hy' := abs_lt.mp hy
  have h1 : 0 < (1/4+Complex.I*z/2).re := by
    have : (1/4+Complex.I*z/2).re = 1/4 - z.im/2 := by simp; ring
    rw [this]; linarith
  have h2 : 0 < (1/4-Complex.I*z/2).re := by
    have : (1/4-Complex.I*z/2).re = 1/4 + z.im/2 := by simp; ring
    rw [this]; linarith
  rw [← (hG.2 _ h1).2, ← (hG.2 _ h2).2, ← Complex.exp_sub, ← Complex.exp_sub,
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  constructor
  · congr 1; simp only [th]; field_simp; ring
  · congr 1; simp only [th]; field_simp; ring

private theorem p3x_ratio_aux (a b c C E t u v : ℝ) (hc : 0 < c) (hcC : c ≤ C) (hE : 0 < E)
    (ht : 1 ≤ t) (ha : a ≤ C * E * u) (hb : c * E * v ≤ b) (hu : u ≤ 1) (hv : t⁻¹ ≤ v) :
    a / b ≤ C / c * t := by
  have ht0 : 0 < t := by linarith
  have hb0 : 0 < c * E * t⁻¹ := by positivity
  have hb1 : c * E * t⁻¹ ≤ b :=
    le_trans (mul_le_mul_of_nonneg_left hv (by positivity)) hb
  rw [div_le_iff₀ (lt_of_lt_of_le hb0 hb1)]
  have hC : 0 < C := lt_of_lt_of_le hc hcC
  calc a ≤ C * E * u := ha
    _ ≤ C * E * 1 := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = C / c * t * (c * E * t⁻¹) := by field_simp
    _ ≤ C / c * t * b := mul_le_mul_of_nonneg_left hb1 (by positivity)

private theorem p3x_gamma_ratio : ∃ M : ℝ, 0 < M ∧ ∀ z : ℂ, 2 ≤ z.re → |z.im| < 1/3 →
    ‖Complex.Gamma (1/4+Complex.I*z/2)‖ / ‖Complex.Gamma (1/4-Complex.I*z/2)‖ ≤ M * z.re ∧
    ‖Complex.Gamma (1/4-Complex.I*z/2)‖ / ‖Complex.Gamma (1/4+Complex.I*z/2)‖ ≤ M * z.re := by
  obtain ⟨c, C, hc, hcC, h⟩ :=
    AnalyticNumberTheory.AnalyticTools.Gamma.norm_complex_gamma_strip_bounds (1/12) (5/12)
  have hC : 0 < C := lt_of_lt_of_le hc hcC
  refine ⟨C/c, by positivity, fun z hx hy => ?_⟩
  have hy' := abs_lt.mp hy
  have e1 : (1/4+Complex.I*z/2) =
      (((1/4 - z.im/2 : ℝ)) : ℂ) + ((z.re/2 : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp <;> ring
  have e2 : (1/4-Complex.I*z/2) =
      (((1/4 + z.im/2 : ℝ)) : ℂ) + ((-(z.re/2) : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp <;> ring
  have ht0 : (0:ℝ) < z.re/2 := by linarith
  have ht : 1 ≤ |z.re/2| := by rw [abs_of_pos ht0]; linarith
  have ht' : 1 ≤ |-(z.re/2)| := by rwa [abs_neg]
  have b1 := h (σ := 1/4 - z.im/2) (t := z.re/2) ⟨by linarith, by linarith⟩ ht
  have b2 := h (σ := 1/4 + z.im/2) (t := -(z.re/2)) ⟨by linarith, by linarith⟩ ht'
  rw [← e1] at b1
  rw [← e2, abs_neg] at b2
  rw [abs_of_pos ht0] at b1 b2
  have ht1 : (1:ℝ) ≤ z.re/2 := by linarith
  have hE : 0 < Real.exp (-(Real.pi / 2) * (z.re/2)) := Real.exp_pos _
  have hu : ∀ s : ℝ, s ≤ 1/2 → (z.re/2) ^ (s - 1/2) ≤ 1 := fun s hs =>
    Real.rpow_le_one_of_one_le_of_nonpos ht1 (by linarith)
  have hv : ∀ s : ℝ, 0 ≤ s → (z.re/2)⁻¹ ≤ (z.re/2) ^ (s - 1/2) := fun s hs => by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
  have hMx : C / c * (z.re/2) ≤ C / c * z.re :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  constructor
  · exact le_trans (p3x_ratio_aux _ _ c C _ _ _ _ hc hcC hE ht1 b1.2 b2.1
      (hu _ (by linarith)) (hv _ (by linarith))) hMx
  · exact le_trans (p3x_ratio_aux _ _ c C _ _ _ _ hc hcC hE ht1 b2.2 b1.1
      (hu _ (by linarith)) (hv _ (by linarith))) hMx

private theorem p3x_exp_log_le (u L : ℝ) (hu : |u| ≤ 1) (hL : 0 ≤ L) :
    Real.exp (u * L) ≤ Real.exp L := by
  apply Real.exp_le_exp.mpr
  have := (abs_le.mp hu).2
  nlinarith

private theorem p3x_re1 (z : ℂ) (r : ℝ) : (-(Complex.I*z*(r:ℂ))).re = z.im * r := by simp

private theorem p3x_re2 (z : ℂ) (r : ℝ) : (Complex.I*z*(r:ℂ)).re = (-z.im) * r := by simp

private theorem p3x_exp_bound : ∃ M : ℝ, 0 < M ∧ ∀ G : ℂ → ℂ, IsLogGamma G →
    ∀ z : ℂ, 2 ≤ z.re → |z.im| < 1/3 →
    ‖Complex.exp (Complex.I * th G z)‖ ^ 2 ≤ M * z.re ∧
    ‖Complex.exp (-(Complex.I * th G z))‖ ^ 2 ≤ M * z.re := by
  obtain ⟨M, hM, h⟩ := p3x_gamma_ratio
  refine ⟨M * 4, by positivity, fun G hG z hx hy => ?_⟩
  obtain ⟨e1, e2⟩ := p3x_exp_sq G hG z hy
  obtain ⟨g1, g2⟩ := h z hx hy
  have hL : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hpi : Real.exp (Real.log Real.pi) ≤ 4 := by
    rw [Real.exp_log Real.pi_pos]; linarith [Real.pi_lt_four]
  have hy1 : |z.im| ≤ 1 := by linarith
  have hy2 : |-z.im| ≤ 1 := by rw [abs_neg]; exact hy1
  have hMx : 0 ≤ M * z.re := by positivity
  constructor
  · rw [← norm_pow, e1, norm_mul, norm_div, Complex.norm_exp, p3x_re1]
    calc _ ≤ M * z.re * 4 := mul_le_mul g1
          (le_trans (p3x_exp_log_le _ _ hy1 hL) hpi) (Real.exp_pos _).le hMx
      _ = M * 4 * z.re := by ring
  · rw [← norm_pow, e2, norm_mul, norm_div, Complex.norm_exp, p3x_re2]
    calc _ ≤ M * z.re * 4 := mul_le_mul g2
          (le_trans (p3x_exp_log_le _ _ hy2 hL) hpi) (Real.exp_pos _).le hMx
      _ = M * 4 * z.re := by ring

private theorem p3x_zeta : ∃ B : ℝ, 0 < B ∧ ∀ z : ℂ, 2 ≤ z.re → |z.im| < 1/3 →
    ‖riemannZeta (1/2+Complex.I*z)‖ ≤ B * z.re := by
  obtain ⟨K₁, hK₁, h⟩ :=
    AnalyticNumberTheory.RiemannZeta.riemannZeta_approx_dirichletPoly_sub_bound (c := 1)
      one_pos (by linarith [Real.pi_gt_three])
  refine ⟨K₁ + 4, by linarith, fun z hx hy => ?_⟩
  have hy' := abs_lt.mp hy
  have e1 : (1/2+Complex.I*z) = (((1/2 - z.im : ℝ)) : ℂ) + ((z.re : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp <;> ring
  have hN1 : z.re ≤ (⌈z.re⌉₊ : ℝ) := Nat.le_ceil _
  have hN2 : (⌈z.re⌉₊ : ℝ) < z.re + 1 := Nat.ceil_lt_add_one (by linarith)
  have hNr : (1:ℝ) ≤ (⌈z.re⌉₊ : ℝ) := by linarith
  have hN0 : 1 ≤ ⌈z.re⌉₊ := by exact_mod_cast hNr
  have habs : |z.re| = z.re := abs_of_pos (by linarith)
  have b := h hN0 (σ := 1/2 - z.im) (t := z.re) (by linarith) (by rw [habs]; linarith)
    (by rw [habs]; linarith)
  rw [← e1, habs] at b
  have hpoly : ‖AnalyticNumberTheory.DirichletSeries.dirichletPoly (fun _ ↦ 1) ⌈z.re⌉₊
      (1/2+Complex.I*z)‖ ≤ (⌈z.re⌉₊ : ℝ) := by
    unfold AnalyticNumberTheory.DirichletSeries.dirichletPoly
    calc _ ≤ ∑ n ∈ Finset.Icc 1 ⌈z.re⌉₊, (1:ℝ) := by
          refine norm_sum_le_of_le _ fun n hn => ?_
          have hn1 := (Finset.mem_Icc.mp hn).1
          rw [one_mul, Complex.norm_natCast_cpow_of_pos (by omega)]
          apply Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1)
          have : (-(1/2+Complex.I*z)).re = -(1/2 - z.im) := by simp; ring
          rw [this]; linarith
      _ = (⌈z.re⌉₊ : ℝ) := by simp
  have h1 : (⌈z.re⌉₊ : ℝ)^(1 - (1/2 - z.im)) / z.re ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    calc (⌈z.re⌉₊ : ℝ)^(1 - (1/2 - z.im)) ≤ (⌈z.re⌉₊ : ℝ)^(1:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hNr (by linarith)
      _ = (⌈z.re⌉₊ : ℝ) := Real.rpow_one _
      _ ≤ 2 * z.re := by linarith
  have h2 : (⌈z.re⌉₊ : ℝ)^(-(1/2 - z.im)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hNr (by linarith)
  have h3 : K₁ * (⌈z.re⌉₊ : ℝ)^(-(1/2 - z.im)) ≤ K₁ := mul_le_of_le_one_right hK₁.le h2
  have h4 := norm_sub_norm_le (riemannZeta (1/2+Complex.I*z))
    (AnalyticNumberTheory.DirichletSeries.dirichletPoly (fun _ ↦ 1) ⌈z.re⌉₊ (1/2+Complex.I*z))
  nlinarith

private theorem p3x_Rr : ∃ B : ℝ, 0 < B ∧ ∀ K : ℕ, 1000 ≤ K → ∀ z ∈ Dom K, ‖Rr K z‖ ≤ B := by
  have hS : IsCompact (Set.Icc (-1/8:ℝ) (9/8) ×ℂ Set.Icc (-(1/100):ℝ) (1/100)) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hc : ContinuousOn Psi (Set.Icc (-1/8:ℝ) (9/8) ×ℂ Set.Icc (-(1/100):ℝ) (1/100)) := by
    intro p hp
    obtain ⟨⟨h1, h2⟩, _⟩ := hp
    exact (analyticAt_Psi p (by linarith) (by linarith)).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hc
  refine ⟨|C| + 1, by positivity, fun K hK z hz => ?_⟩
  obtain ⟨hp1, hp2, hp3⟩ := p_mem_strip K hK z hz
  have hPsi := hC _ (show _ ∈ (Set.Icc (-1/8:ℝ) (9/8) ×ℂ Set.Icc (-(1/100):ℝ) (1/100)) from
    ⟨⟨hp1.le, hp2.le⟩, abs_le.mp hp3⟩)
  obtain ⟨hx, -, -⟩ := p3x_range K hK z hz
  have hre : (z/(2*(Real.pi:ℂ))).re = z.re/(2*Real.pi) := by
    rw [show (2*(Real.pi:ℂ)) = ((2*Real.pi:ℝ):ℂ) by push_cast; ring, Complex.div_ofReal_re]
  have hy : 1 ≤ ‖z/(2*(Real.pi:ℂ))‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [hre, le_div_iff₀ (by positivity)]
    linarith
  have hne : z/(2*(Real.pi:ℂ)) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hy; linarith
  have hcp : ‖(z/(2*(Real.pi:ℂ)))^(-1/4:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_cpow_of_ne_zero hne]
    have h4 : (-1/4:ℂ) = ((-1/4:ℝ):ℂ) := by push_cast; ring
    rw [h4, Complex.ofReal_re, Complex.ofReal_im, mul_zero, Real.exp_zero, div_one]
    exact Real.rpow_le_one_of_one_le_of_nonpos hy (by norm_num)
  rw [Rr_eq, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  calc _ ≤ 1 * (|C| + 1) :=
        mul_le_mul hcp (by linarith [le_abs_self C]) (norm_nonneg _) zero_le_one
    _ = |C| + 1 := one_mul _

private theorem p3x_cos (G : ℂ → ℂ) (z : ℂ) (n : ℕ) (hn : 1 ≤ n) (hy : |z.im| < 1/3) :
    ‖Complex.cos (th G z - z*(Real.log n:ℂ))‖ ≤
      (‖Complex.exp (Complex.I * th G z)‖ + ‖Complex.exp (-(Complex.I * th G z))‖) / 2 * n := by
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hL : 0 ≤ Real.log n := Real.log_nonneg hnr
  have hexp : Real.exp (Real.log n) = n := Real.exp_log (by linarith)
  have hy1 : |z.im| ≤ 1 := by linarith
  have hy2 : |-z.im| ≤ 1 := by rw [abs_neg]; exact hy1
  have e1 : Complex.exp ((th G z - z*(Real.log n:ℂ)) * Complex.I) =
      Complex.exp (Complex.I * th G z) * Complex.exp (-(Complex.I*z*(Real.log n:ℂ))) := by
    rw [← Complex.exp_add]; congr 1; ring
  have e2 : Complex.exp (-(th G z - z*(Real.log n:ℂ)) * Complex.I) =
      Complex.exp (-(Complex.I * th G z)) * Complex.exp (Complex.I*z*(Real.log n:ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have n1 : ‖Complex.exp (-(Complex.I*z*(Real.log n:ℂ)))‖ ≤ n := by
    rw [Complex.norm_exp, p3x_re1]
    exact le_trans (p3x_exp_log_le _ _ hy1 hL) hexp.le
  have n2 : ‖Complex.exp (Complex.I*z*(Real.log n:ℂ))‖ ≤ n := by
    rw [Complex.norm_exp, p3x_re2]
    exact le_trans (p3x_exp_log_le _ _ hy2 hL) hexp.le
  rw [Complex.cos, e1, e2, norm_div]
  have h2 : ‖(2:ℂ)‖ = 2 := by simp
  rw [h2]
  have t1 : ‖Complex.exp (Complex.I * th G z) * Complex.exp (-(Complex.I*z*(Real.log n:ℂ)))‖ ≤
      ‖Complex.exp (Complex.I * th G z)‖ * n := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left n1 (norm_nonneg _)
  have t2 : ‖Complex.exp (-(Complex.I * th G z)) * Complex.exp (Complex.I*z*(Real.log n:ℂ))‖ ≤
      ‖Complex.exp (-(Complex.I * th G z))‖ * n := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left n2 (norm_nonneg _)
  have t3 := norm_add_le
    (Complex.exp (Complex.I * th G z) * Complex.exp (-(Complex.I*z*(Real.log n:ℂ))))
    (Complex.exp (-(Complex.I * th G z)) * Complex.exp (Complex.I*z*(Real.log n:ℂ)))
  linarith

theorem apriori : ∃ A : ℝ, 0 < A ∧ ∀ (K : ℕ), 1000 ≤ K → ∀ G : ℂ → ℂ, IsLogGamma G →
    ∀ z ∈ Dom K, ‖Zf G z‖ ≤ A*(K:ℝ)^4 ∧ ‖Yf G K z‖ ≤ A*(K:ℝ)^4 := by
  obtain ⟨M, hM, hexp⟩ := p3x_exp_bound
  obtain ⟨B, hB, hzeta⟩ := p3x_zeta
  obtain ⟨Br, hBr, hRr⟩ := p3x_Rr
  refine ⟨8 * (8*M+1) * B + Br + 2 * (8*M+1), by positivity, fun K hK G hG z hz => ?_⟩
  obtain ⟨hx, hx2, hy⟩ := p3x_range K hK z hz
  have hx' : 2 ≤ z.re := by linarith [Real.pi_gt_three]
  have hKr : (1000:ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0:ℝ) < K := by linarith
  have hK1 : (1:ℝ) ≤ K := by linarith
  obtain ⟨E1, E2⟩ := hexp G hG z hx' hy
  have hB1 : ∀ a : ℝ, 0 ≤ a → a ^ 2 ≤ M * z.re → a ≤ (8*M+1) * K := by
    intro a ha h
    have h' : a ^ 2 ≤ ((8*M+1) * K) ^ 2 := by
      have : M * z.re ≤ M * (8 * (K:ℝ)^2) := mul_le_mul_of_nonneg_left hx2 hM.le
      nlinarith [mul_pos hM hM, sq_nonneg (K:ℝ)]
    exact (pow_le_pow_iff_left₀ ha (by positivity) two_ne_zero).mp h'
  have F1 := hB1 _ (norm_nonneg _) E1
  have F2 := hB1 _ (norm_nonneg _) E2
  have hz1 : ‖riemannZeta (1/2+Complex.I*z)‖ ≤ 8 * B * (K:ℝ)^2 := by
    refine le_trans (hzeta z hx' hy) ?_
    have := mul_le_mul_of_nonneg_left hx2 hB.le
    linarith
  have hK3 : (K:ℝ)^3 ≤ (K:ℝ)^4 := pow_le_pow_right₀ hK1 (by norm_num)
  have hK04 : (1:ℝ) ≤ (K:ℝ)^4 := one_le_pow₀ hK1
  constructor
  · simp only [Zf]
    rw [norm_mul]
    calc _ ≤ ((8*M+1) * K) * (8 * B * (K:ℝ)^2) :=
          mul_le_mul F1 hz1 (norm_nonneg _) (by positivity)
      _ = 8 * (8*M+1) * B * (K:ℝ)^3 := by ring
      _ ≤ 8 * (8*M+1) * B * (K:ℝ)^4 := mul_le_mul_of_nonneg_left hK3 (by positivity)
      _ ≤ _ := by nlinarith [mul_pos hBr (pow_pos hK0 4), mul_pos hM (pow_pos hK0 4), pow_pos hK0 4]
  · simp only [Yf]
    have hsum : ‖∑ n ∈ Finset.Icc 1 K,
        2*Complex.cos (th G z-z*(Real.log n:ℂ))/(Real.sqrt n:ℂ)‖ ≤
        ∑ n ∈ Finset.Icc 1 K, 2 * (8*M+1) * (K:ℝ)^2 := by
      refine norm_sum_le_of_le _ fun n hn => ?_
      obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
      have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn1
      have hnK : (n:ℝ) ≤ K := by exact_mod_cast hn2
      have hs : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr hnr
      have hc := p3x_cos G z n hn1 hy
      have h2 : ‖(2:ℂ)‖ = 2 := by simp
      rw [norm_div, norm_mul, h2, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      refine le_trans (div_le_self (by positivity) hs) ?_
      have hc2 : ‖Complex.cos (th G z - z*(Real.log n:ℂ))‖ ≤ (8*M+1) * K * K := by
        refine le_trans hc ?_
        apply mul_le_mul _ hnK (by linarith) (by positivity)
        linarith
      nlinarith
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hsum
    have hR := hRr K hK z hz
    have hadd := norm_add_le (Rr K z)
      (∑ n ∈ Finset.Icc 1 K, 2*Complex.cos (th G z-z*(Real.log n:ℂ))/(Real.sqrt n:ℂ))
    have hcast : ((K + 1 - 1 : ℕ) : ℝ) = K := by simp
    rw [hcast] at hsum
    have e3 : (K:ℝ) * (2 * (8*M+1) * (K:ℝ)^2) = 2 * (8*M+1) * (K:ℝ)^3 := by ring
    have h5 : 2 * (8*M+1) * (K:ℝ)^3 ≤ 2 * (8*M+1) * (K:ℝ)^4 :=
      mul_le_mul_of_nonneg_left hK3 (by positivity)
    have h6 : Br ≤ Br * (K:ℝ)^4 := le_mul_of_one_le_right hBr.le hK04
    have h7 : 0 ≤ 8 * (8*M+1) * B * (K:ℝ)^4 := by positivity
    calc _ ≤ Br + 2 * (8*M+1) * (K:ℝ)^3 := by linarith
      _ ≤ (8 * (8*M+1) * B + Br + 2 * (8*M+1)) * (K:ℝ)^4 := by nlinarith

end SM23

open AnalyticNumberTheory.RiemannZeta
namespace SM23

/-- Step 1: on the real axis `Zf` is the Hardy function. -/
private theorem p4ax_Zf (G : ℂ → ℂ) (hG : IsLogGamma G) (u : ℝ) :
    Zf G (u:ℂ) = (hardyZ u : ℂ) := by
  rw [hardyZ_eq_gammaUnit_mul_zeta, ← exp_I_th_ofReal G hG u]
  simp only [Zf, mul_comm]

private theorem p4ax_sum_reindex (f : ℕ → ℂ) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, f n) = ∑ m ∈ Finset.range N, f (m+1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega), ih]

private theorem p4ax_cos (τ : ℝ) (U : ℂ) (hU : ‖U‖ = 1)
    (h : Complex.exp (Complex.I * (τ:ℂ)) = U) (w : ℝ) :
    Real.cos (τ - w) = Real.cos (U.arg - w) := by
  have h1 : Complex.exp ((U.arg:ℂ) * Complex.I) = U := by
    have := Complex.norm_mul_exp_arg_mul_I U
    rw [hU] at this
    simpa using this
  rw [← h1] at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have h2 : τ = U.arg + n * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simpa using this
  rw [h2, show U.arg + n * (2 * Real.pi) - w = (U.arg - w) + n * (2 * Real.pi) by ring,
    Real.cos_add_int_mul_two_pi]

/-- Step 2: the main sum. -/
private theorem p4ax_sum (G : ℂ → ℂ) (hG : IsLogGamma G) (u : ℝ) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, 2*Complex.cos (th G (u:ℂ)-(u:ℂ)*(Real.log n:ℂ))/(Real.sqrt n:ℂ))
      = ((2*∑ m ∈ Finset.range N,
          Real.cos ((hardyGammaUnit u).arg-u*Real.log ((m:ℝ)+1))/Real.sqrt ((m:ℝ)+1) : ℝ) : ℂ) := by
  have hτ : th G (u:ℂ) = (((th G (u:ℂ)).re : ℝ) : ℂ) := by
    apply Complex.ext
    · simp
    · simp [th_ofReal_im G hG u]
  have hexp := exp_I_th_ofReal G hG u
  rw [hτ] at hexp
  rw [p4ax_sum_reindex, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [hτ, ← p4ax_cos _ _ (norm_hardyGammaUnit u) hexp]
  push_cast
  ring

private theorem p4ax_special (c₀ s : ℝ) (h0 : c₀^2/2-c₀-1/8 = -(1/2))
    (hc : Real.cos (Real.pi*c₀) = 0) (hs : Real.sin (Real.pi*c₀) = s) :
    riemannSiegelCorrection c₀ * (-(Real.pi*s)) = Real.pi*(c₀-1) := by
  have hnum : HasDerivAt (fun c : ℝ => Real.cos (Real.pi*(c^2/2-c-1/8)))
      (Real.pi*(c₀-1)) c₀ := by
    have h1 : HasDerivAt (fun c : ℝ => Real.pi*(c^2/2-c-1/8)) (Real.pi*(c₀-1)) c₀ := by
      have := (((hasDerivAt_pow 2 c₀).div_const 2).sub (hasDerivAt_id c₀)).sub_const (1/8)
      have := this.const_mul Real.pi
      convert this using 1
      · funext c; simp
      · simp
    have := h1.cos
    convert this using 1
    rw [h0, show Real.pi * -(1/2) = -(Real.pi/2) by ring, Real.sin_neg, Real.sin_pi_div_two]
    ring
  have hden : HasDerivAt (fun c : ℝ => Real.cos (Real.pi*c)) (-(Real.pi*s)) c₀ := by
    have h1 : HasDerivAt (fun c : ℝ => Real.pi*c) Real.pi c₀ := by
      simpa using (hasDerivAt_id c₀).const_mul Real.pi
    have := h1.cos
    convert this using 1
    rw [hs]; ring
  have hn0 : Real.cos (Real.pi*(c₀^2/2-c₀-1/8)) = 0 := by
    rw [h0, show Real.pi * -(1/2) = -(Real.pi/2) by ring, Real.cos_neg, Real.cos_pi_div_two]
  have t1 := hasDerivAt_iff_tendsto_slope.mp hnum
  have t2 := hasDerivAt_iff_tendsto_slope.mp hden
  have t3 : Filter.Tendsto riemannSiegelCorrection (nhdsWithin c₀ {c₀}ᶜ)
      (nhds (riemannSiegelCorrection c₀)) :=
    (continuous_riemannSiegelCorrection.tendsto c₀).mono_left nhdsWithin_le_nhds
  have t4 := t3.mul t2
  have he : (fun c => riemannSiegelCorrection c * slope (fun c : ℝ => Real.cos (Real.pi*c)) c₀ c)
      = slope (fun c : ℝ => Real.cos (Real.pi*(c^2/2-c-1/8))) c₀ := by
    funext c
    simp only [slope, vsub_eq_sub, smul_eq_mul, hn0, hc, sub_zero]
    rw [← cos_mul_riemannSiegelCorrection c]; ring
  rw [he] at t4
  exact tendsto_nhds_unique t4 t1

private theorem p4ax_half : riemannSiegelCorrection (1/2) = 1/2 := by
  have h := p4ax_special (1/2) 1 (by norm_num)
    (by rw [show Real.pi*(1/2) = Real.pi/2 by ring, Real.cos_pi_div_two])
    (by rw [show Real.pi*(1/2) = Real.pi/2 by ring, Real.sin_pi_div_two])
  have := Real.pi_pos
  nlinarith

private theorem p4ax_three_half : riemannSiegelCorrection (3/2) = 1/2 := by
  have e : Real.pi*(3/2) = Real.pi/2 + Real.pi := by ring
  have h := p4ax_special (3/2) (-1) (by norm_num)
    (by rw [e, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero])
    (by rw [e, Real.sin_add_pi, Real.sin_pi_div_two])
  have := Real.pi_pos
  nlinarith

private theorem p4ax_cos_ne (p : ℝ) (h0 : 0 ≤ p) (h1 : p < 1) (ha : p ≠ 1/4) (hb : p ≠ 3/4) :
    Real.cos (2*Real.pi*p) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp h
  have hpi := Real.pi_pos
  have hp : p = (2*(k:ℝ)+1)/4 := by
    have : Real.pi * (2*p) = Real.pi * ((2*k+1)/2) := by rw [← mul_assoc, mul_comm Real.pi 2, hk]; ring
    have := mul_left_cancel₀ hpi.ne' this
    linarith
  have hk0 : (-1:ℝ) < k := by linarith
  have hk1 : (k:ℝ) < 2 := by linarith
  have hk0' : (-1:ℤ) < k := by exact_mod_cast hk0
  have hk1' : k < 2 := by exact_mod_cast hk1
  have : k = 0 ∨ k = 1 := by omega
  rcases this with rfl | rfl
  · apply ha; rw [hp]; norm_num
  · apply hb; rw [hp]; norm_num

/-- Step 3: the correction term. -/
private theorem p4ax_Rr (u : ℝ) (hu : 0 < u) (N : ℕ)
    (hN : ⌊Real.sqrt (u/(2*Real.pi))⌋₊ = N) (hN1 : 1 ≤ N) :
    Rr N (u:ℂ) = (((-1:ℝ)^(N+1)*(Real.sqrt (Real.sqrt (u/(2*Real.pi))))⁻¹*
      riemannSiegelCorrection (2*(Real.sqrt (u/(2*Real.pi))-N)) : ℝ) : ℂ) := by
  have hpi := Real.pi_pos
  have hY : 0 < u/(2*Real.pi) := by positivity
  generalize hYd : u/(2*Real.pi) = Y at *
  have hy : (u:ℂ)/(2*(Real.pi:ℂ)) = (Y:ℂ) := by rw [← hYd]; push_cast; ring
  have hx0 : 0 ≤ Real.sqrt Y := Real.sqrt_nonneg _
  have hp0 : 0 ≤ Real.sqrt Y - N := by
    rw [← hN]; linarith [Nat.floor_le hx0]
  have hp1 : Real.sqrt Y - N < 1 := by
    rw [← hN]; linarith [Nat.lt_floor_add_one (Real.sqrt Y)]
  have hsq : (Y:ℂ)^(1/2:ℂ) = (Real.sqrt Y : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hY.le]; push_cast; rfl
  have hq : (Y:ℂ)^(-1/4:ℂ) = (((Real.sqrt (Real.sqrt Y))⁻¹ : ℝ) : ℂ) := by
    have : (Real.sqrt (Real.sqrt Y))⁻¹ = Y^(-1/4:ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hY.le, ← Real.rpow_neg hY.le]
      norm_num
    rw [this, Complex.ofReal_cpow hY.le]; push_cast; rfl
  have hsign : (-1:ℂ)^(N-1) = (((-1:ℝ)^(N+1) : ℝ) : ℂ) := by
    obtain ⟨k, rfl⟩ : ∃ k, N = k+1 := ⟨N-1, by omega⟩
    push_cast
    simp [pow_succ]
  simp only [Rr]
  rw [hy, hsq, hq, hsign]
  set p : ℝ := Real.sqrt Y - N with hp
  have hpc : (Real.sqrt Y : ℂ) - (N:ℂ) = (p:ℂ) := by rw [hp]; push_cast; rfl
  rw [hpc]
  have e1 : ((p:ℂ) = 1/4) ↔ p = 1/4 := by
    rw [show (1/4:ℂ) = ((1/4:ℝ):ℂ) by push_cast; rfl, Complex.ofReal_inj]
  have e2 : ((p:ℂ) = 3/4) ↔ p = 3/4 := by
    rw [show (3/4:ℂ) = ((3/4:ℝ):ℂ) by push_cast; rfl, Complex.ofReal_inj]
  have key : (if (p:ℂ) = 1/4 ∨ (p:ℂ) = 3/4 then (1/2:ℂ) else
      Complex.cos (2*(Real.pi:ℂ)*((p:ℂ)^2-(p:ℂ)-1/16))/Complex.cos (2*(Real.pi:ℂ)*(p:ℂ)))
      = ((riemannSiegelCorrection (2*p) : ℝ) : ℂ) := by
    split_ifs with h
    · rw [e1, e2] at h
      rcases h with h | h
      · rw [h, show (2*(1/4):ℝ) = 1/2 by norm_num, p4ax_half]; push_cast; rfl
      · rw [h, show (2*(3/4):ℝ) = 3/2 by norm_num, p4ax_three_half]; push_cast; rfl
    · rw [e1, e2] at h
      rw [not_or] at h
      have hne := p4ax_cos_ne p hp0 hp1 h.1 h.2
      rw [riemannSiegelCorrection_eq_cos_quotient (by rwa [show Real.pi*(2*p) = 2*Real.pi*p by ring])]
      rw [show Real.pi*((2*p)^2/2-2*p-1/8) = 2*Real.pi*(p^2-p-1/16) by ring,
        show Real.pi*(2*p) = 2*Real.pi*p by ring]
      push_cast
      rfl
  rw [key]
  push_cast
  ring

theorem real_axis : ∃ C : ℝ, 0 < C ∧ ∀ G : ℂ → ℂ, IsLogGamma G → ∀ u : ℝ, 8*Real.pi ≤ u →
    ∀ N : ℕ, ⌊Real.sqrt (u/(2*Real.pi))⌋₊ = N →
    ‖Zf G (u:ℂ) - Yf G N (u:ℂ)‖ ≤ C*u^(-(3/4:ℝ)) := by
  obtain ⟨C, hC, h⟩ := hardyZ_riemannSiegel_first_correction
  refine ⟨C, hC, ?_⟩
  intro G hG u hu N hN
  have hpi := Real.pi_pos
  have hu0 : 0 < u := by linarith
  have hN1 : 1 ≤ N := by
    rw [← hN]
    apply Nat.le_floor
    rw [Nat.cast_one]
    apply Real.one_le_sqrt.mpr
    rw [le_div_iff₀ (by positivity)]
    linarith
  have H := h hu
  simp only [hN] at H
  rw [← Real.norm_eq_abs, ← Complex.norm_real] at H
  convert H using 2
  rw [p4ax_Zf G hG, Yf, p4ax_sum G hG, p4ax_Rr u hu0 N hN hN1]
  push_cast
  ring

end SM23

open AnalyticNumberTheory.RiemannZeta
namespace SM23

private lemma p4bx_log (e : ℝ) (he : |e| ≤ 1/2) : |Real.log (1+e) - e| ≤ 2*e^2 := by
  obtain ⟨he1, he2⟩ := abs_le.mp he
  have hpos : 0 < 1+e := by linarith
  have h1 : Real.log (1+e) ≤ e := by
    have := Real.log_le_sub_one_of_pos hpos; linarith
  have h2 : -Real.log (1+e) ≤ -e + 2*e^2 := by
    have := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at this
    have h3 : (1+e)⁻¹ ≤ 1 - e + 2*e^2 := by
      rw [inv_eq_one_div, div_le_iff₀ hpos]
      nlinarith [sq_nonneg e, mul_nonneg (sq_nonneg e) (show (0:ℝ) ≤ 1+2*e by linarith)]
    linarith
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg e]

private lemma p4bx_neg_one_sq (m : ℕ) : (-1:ℝ)^(m^2) = (-1)^m := by
  rcases Nat.even_or_odd m with h | h
  · rw [h.neg_one_pow, (h.pow_of_ne_zero (by norm_num)).neg_one_pow]
  · rw [h.neg_one_pow, (h.pow).neg_one_pow]

private lemma p4bx_phase (m : ℕ) (hm : 1000 ≤ m) (x : ℝ) (hx : |x - m| ≤ 2/m) :
    |Real.cos (hardyPhase (2*Real.pi*x^2) - 2*Real.pi*x^2*Real.log m)
      - (-1)^m * Real.cos (Real.pi/8)| ≤ 300/(m:ℝ)^2 := by
  have hm' : (1000:ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0:ℝ) < m := by linarith
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 1/m := ⟨_, rfl⟩
  have hapos : 0 < a := by rw [ha]; positivity
  have ham : a * m = 1 := by rw [ha]; field_simp
  have ha1 : a ≤ 1/1000 := by
    rw [ha]; exact one_div_le_one_div_of_le (by norm_num) hm'
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = x - m := ⟨_, rfl⟩
  have hp2 : |p| ≤ 2*a := by rw [hp, ha]; convert hx using 1; ring
  obtain ⟨hpl, hpu⟩ := abs_le.mp hp2
  have hxe : x = m + p := by rw [hp]; ring
  have hxpos : 0 < x := by linarith
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = p*a := ⟨_, rfl⟩
  have hpsq : p^2 ≤ 4*a^2 := by
    have := pow_le_pow_left₀ (abs_nonneg p) hp2 2
    rw [sq_abs] at this; linarith
  have hesq : e^2 ≤ 4*a^4 := by
    rw [he]; nlinarith [sq_nonneg a, sq_nonneg p]
  have he2 : |e| ≤ 1/2 := by
    rw [he, abs_mul, abs_of_pos hapos]
    nlinarith [abs_nonneg p]
  have hlog : Real.log x = Real.log m + Real.log (1+e) := by
    rw [← Real.log_mul hmpos.ne' (by have := abs_le.mp he2; linarith)]
    congr 1; rw [hxe, he]; linear_combination (-p) * ham
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = Real.log (1+e) - e := ⟨_, rfl⟩
  have hδb : |δ| ≤ 8*a^4 := by
    rw [hδ]; exact (p4bx_log e he2).trans (by linarith)
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.pi*(3*p^2 + 2*p^3*a + 2*x^2*δ) := ⟨_, rfl⟩
  have hx2 : x^2 * a^2 ≤ 4 := by
    have h1 : x * a = 1 + p*a := by rw [hxe]; linear_combination ham
    have h2 : 0 ≤ x*a := by positivity
    have h3 : x * a ≤ 2 := by rw [h1]; nlinarith
    nlinarith
  have hEb : |E| ≤ 300*a^2 := by
    have h1 : |p^3*a| ≤ a^2 := by
      rw [abs_mul, abs_pow, abs_of_pos hapos]
      have := pow_le_pow_left₀ (abs_nonneg p) hp2 3
      have ha2 : a^2 ≤ 1/8 := by nlinarith
      have h8 : (2*a)^3 * a ≤ a^2 := by nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr ha2)]
      nlinarith
    have h2 : |x^2*δ| ≤ 32*a^2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
      calc x^2*|δ| ≤ x^2*(8*a^4) := by gcongr
        _ = 8*a^2*(x^2*a^2) := by ring
        _ ≤ 8*a^2*4 := by gcongr
        _ = 32*a^2 := by ring
    obtain ⟨h1l, h1u⟩ := abs_le.mp h1
    obtain ⟨h2l, h2u⟩ := abs_le.mp h2
    have h3 : |3*p^2 + 2*p^3*a + 2*x^2*δ| ≤ 78*a^2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg p]
    rw [hE, abs_mul, abs_of_pos Real.pi_pos]
    have hpi := Real.pi_lt_d2
    calc Real.pi * |3*p^2 + 2*p^3*a + 2*x^2*δ| ≤ 3.15 * (78*a^2) :=
          mul_le_mul hpi.le h3 (abs_nonneg _) (by norm_num)
      _ ≤ 300*a^2 := by linarith [sq_nonneg a]
  have hphase : hardyPhase (2*Real.pi*x^2) - 2*Real.pi*x^2*Real.log m
      = -(((m^2:ℕ):ℝ)*Real.pi - (E - Real.pi/8)) := by
    unfold hardyPhase
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, hlog,
      show Real.log (1+e) = e + δ by rw [hδ]; ring, hE, he]
    push_cast
    rw [hxe]
    linear_combination (Real.pi * (2*p*m + 4*p^2)) * ham
  rw [hphase, Real.cos_neg, Real.cos_nat_mul_pi_sub, p4bx_neg_one_sq, ← mul_sub, abs_mul, abs_pow,
    abs_neg, abs_one, one_pow, one_mul]
  have h := Real.abs_cos_sub_cos_le (E - Real.pi/8) (-(Real.pi/8))
  rw [Real.cos_neg] at h
  have h3 : 300/(m:ℝ)^2 = 300*a^2 := by rw [ha]; ring
  rw [h3]
  refine h.trans ?_
  convert hEb using 2; ring

private lemma p4bx_invsqrt (m : ℕ) (hm : 1000 ≤ m) (x : ℝ) (hx : |x - m| ≤ 2/m) :
    |(Real.sqrt x)⁻¹ - (Real.sqrt m)⁻¹| ≤ 4/((m:ℝ)^2*Real.sqrt m) := by
  have hm' : (1000:ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0:ℝ) < m := by linarith
  have h2m : 2/(m:ℝ) ≤ 1 := by rw [div_le_one hmpos]; linarith
  obtain ⟨hl, hu⟩ := abs_le.mp hx
  have hxpos : 0 < x := by linarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = Real.sqrt m := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = Real.sqrt x := ⟨_, rfl⟩
  have hApos : 0 < A := by rw [hA]; exact Real.sqrt_pos.mpr hmpos
  have hBpos : 0 < B := by rw [hB]; exact Real.sqrt_pos.mpr hxpos
  have hA2 : A^2 = m := by rw [hA]; exact Real.sq_sqrt hmpos.le
  have hB2 : B^2 = x := by rw [hB]; exact Real.sq_sqrt hxpos.le
  have hBA : A/2 ≤ B := by
    rw [hB]; apply Real.le_sqrt_of_sq_le
    have : (A/2)^2 = m/4 := by rw [← hA2]; ring
    rw [this]; linarith
  rw [← hA, ← hB]
  have h0 : B⁻¹ - A⁻¹ = (m - x)/((A+B)*A*B) := by
    rw [← hA2, ← hB2]; field_simp; ring
  have h1 : |(m:ℝ) - x| ≤ 2/m := by rw [abs_sub_comm]; exact hx
  have h3 : |(m:ℝ) - x| * m ≤ 2 := by rwa [le_div_iff₀ hmpos] at h1
  have h4 : A^2 ≤ 2*((A+B)*B) := by
    nlinarith [mul_nonneg hApos.le (sub_nonneg.mpr hBA), mul_nonneg hBpos.le (sub_nonneg.mpr hBA)]
  rw [h0, abs_div, abs_of_pos (show 0 < (A+B)*A*B by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
  calc |(m:ℝ)-x| * ((m:ℝ)^2*A) = (|(m:ℝ)-x| * m) * (m*A) := by ring
    _ ≤ 2*(m*A) := by gcongr
    _ = 2*A*A^2 := by rw [← hA2]; ring
    _ ≤ 2*A*(2*((A+B)*B)) := by gcongr
    _ = 4*((A+B)*A*B) := by ring

private lemma p4bx_core (m : ℕ) (hm : 1000 ≤ m) (x c : ℝ) (hx : |x - m| ≤ 2/m)
    (hc : |c - (-1)^m * Real.cos (Real.pi/8)| ≤ 304/(m:ℝ)^2) :
    |(-1)^(m-1) * (Real.sqrt x)⁻¹ * (2*Real.cos (2*Real.pi*(x-m)^2 - Real.pi/8))
      + 2*c/Real.sqrt m| ≤ 700/((m:ℝ)*Real.sqrt m) := by
  have hm' : (1000:ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0:ℝ) < m := by linarith
  have hr := p4bx_invsqrt m hm x hx
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 1/m := ⟨_, rfl⟩
  have hapos : 0 < a := by rw [ha]; positivity
  have ha1 : a ≤ 1 := by
    rw [ha, div_le_one hmpos]; linarith
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (Real.sqrt m)⁻¹ := ⟨_, rfl⟩
  have hwpos : 0 < w := by rw [hw]; exact inv_pos.mpr (Real.sqrt_pos.mpr hmpos)
  obtain ⟨r, hrd⟩ : ∃ r : ℝ, r = (Real.sqrt x)⁻¹ := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (-1)^m := ⟨_, rfl⟩
  have hsabs : |s| = 1 := by rw [hs, abs_pow, abs_neg, abs_one, one_pow]
  have hsm : (-1:ℝ)^(m-1) = -s := by
    obtain ⟨n, rfl⟩ : ∃ n, m = n+1 := ⟨m-1, by omega⟩
    rw [hs, Nat.add_sub_cancel, pow_succ]; ring
  obtain ⟨cA, hcA⟩ : ∃ cA : ℝ, cA = Real.cos (2*Real.pi*(x-m)^2 - Real.pi/8) := ⟨_, rfl⟩
  obtain ⟨c8, hc8⟩ : ∃ c8 : ℝ, c8 = Real.cos (Real.pi/8) := ⟨_, rfl⟩
  have hp2 : (x-m)^2 ≤ 4*a^2 := by
    have := pow_le_pow_left₀ (abs_nonneg (x-m)) hx 2
    rw [sq_abs] at this
    refine this.trans (le_of_eq ?_); rw [ha]; ring
  have hcAb : |cA - c8| ≤ 26*a^2 := by
    have h := Real.abs_cos_sub_cos_le (2*Real.pi*(x-m)^2 - Real.pi/8) (-(Real.pi/8))
    rw [Real.cos_neg, ← hcA, ← hc8] at h
    refine h.trans ?_
    have e : 2*Real.pi*(x-m)^2 - Real.pi/8 - -(Real.pi/8) = 2*Real.pi*(x-m)^2 := by ring
    rw [e, abs_of_nonneg (by positivity)]
    have hpi := Real.pi_lt_d2
    calc 2*Real.pi*(x-m)^2 ≤ 2*3.15*(4*a^2) := by gcongr
      _ ≤ 26*a^2 := by linarith [sq_nonneg a]
  have hrb : |r - w| ≤ 4*a^2*w := by
    rw [hrd, hw]; refine hr.trans (le_of_eq ?_); rw [ha]; field_simp
  have hcb : |c - s*c8| ≤ 304*a^2 := by
    rw [hs, hc8]; refine hc.trans (le_of_eq ?_); rw [ha]; ring
  have hgoal : 700/((m:ℝ)*Real.sqrt m) = 700*a*w := by rw [ha, hw]; field_simp
  rw [hsm, ← hrd, ← hcA, hgoal,
    show -s*r*(2*cA) + 2*c/Real.sqrt m
      = (-2*s*cA)*(r-w) + (-2*s*w)*(cA-c8) + 2*w*(c-s*c8) by rw [hw]; field_simp; ring]
  have hcA1 : |cA| ≤ 1 := by rw [hcA]; exact Real.abs_cos_le_one _
  have t1 : |(-2*s*cA)*(r-w)| ≤ 2*(4*a^2*w) := by
    rw [abs_mul, abs_mul, abs_mul, hsabs]
    have : |(-2:ℝ)| = 2 := by norm_num
    rw [this]
    calc 2*1*|cA| * |r-w| ≤ 2*1*1*(4*a^2*w) := by gcongr
      _ = 2*(4*a^2*w) := by ring
  have t2 : |(-2*s*w)*(cA-c8)| ≤ 2*w*(26*a^2) := by
    rw [abs_mul, abs_mul, abs_mul, hsabs, abs_of_pos hwpos]
    have : |(-2:ℝ)| = 2 := by norm_num
    rw [this]
    calc 2*1*w * |cA-c8| ≤ 2*1*w*(26*a^2) := by gcongr
      _ = 2*w*(26*a^2) := by ring
  have t3 : |2*w*(c-s*c8)| ≤ 2*w*(304*a^2) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2*w)]
    gcongr
  refine (abs_add_three _ _ _).trans ?_
  have haw : a^2*w ≤ a*w := by
    have : a^2 ≤ a := by nlinarith
    exact mul_le_mul_of_nonneg_right this hwpos.le
  nlinarith [mul_pos hapos hwpos]

private noncomputable def p4bxPsi (p : ℝ) : ℝ :=
  Real.cos (2*Real.pi*(p^2-p-1/16))/Real.cos (2*Real.pi*p)

private lemma p4bx_psi_add (p : ℝ) (hp : Real.cos (2*Real.pi*p) ≠ 0) :
    p4bxPsi p + p4bxPsi (p+1) = 2*Real.cos (2*Real.pi*p^2 - Real.pi/8) := by
  unfold p4bxPsi
  have h1 : 2*Real.pi*(p+1) = 2*Real.pi*p + 2*Real.pi := by ring
  have h2 : 2*Real.pi*(p^2-p-1/16) = (2*Real.pi*p^2 - Real.pi/8) - 2*Real.pi*p := by ring
  have h3 : 2*Real.pi*((p+1)^2-(p+1)-1/16) = (2*Real.pi*p^2 - Real.pi/8) + 2*Real.pi*p := by ring
  rw [h1, Real.cos_add_two_pi, h2, h3, Real.cos_sub, Real.cos_add]
  field_simp
  ring

private lemma p4bx_cpow_half (y : ℝ) (hy : 0 ≤ y) :
    ((y:ℂ))^(1/2:ℂ) = ((Real.sqrt y : ℝ):ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hy]; norm_num

private lemma p4bx_cpow_quarter (y : ℝ) (hy : 0 ≤ y) :
    ((y:ℂ))^(-1/4:ℂ) = (((Real.sqrt (Real.sqrt y))⁻¹ : ℝ):ℂ) := by
  have h : (Real.sqrt (Real.sqrt y))⁻¹ = y^(-(1/4):ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hy, Real.rpow_neg hy]; norm_num
  rw [h, Complex.ofReal_cpow hy]; norm_num

private lemma p4bx_Rr (K : ℕ) (u : ℝ) (hu : 0 ≤ u)
    (h1 : Real.sqrt (u/(2*Real.pi)) - K ≠ 1/4) (h2 : Real.sqrt (u/(2*Real.pi)) - K ≠ 3/4) :
    Rr K (u:ℂ) = (((-1)^(K-1) * (Real.sqrt (Real.sqrt (u/(2*Real.pi))))⁻¹
      * p4bxPsi (Real.sqrt (u/(2*Real.pi)) - K) : ℝ) : ℂ) := by
  have hy : (u:ℂ)/(2*(Real.pi:ℂ)) = ((u/(2*Real.pi):ℝ):ℂ) := by push_cast; ring
  have hy0 : 0 ≤ u/(2*Real.pi) := by positivity
  simp only [Rr]
  rw [hy, p4bx_cpow_half _ hy0, p4bx_cpow_quarter _ hy0]
  have hp : ((Real.sqrt (u/(2*Real.pi)):ℝ):ℂ) - (K:ℂ)
      = ((Real.sqrt (u/(2*Real.pi)) - K : ℝ):ℂ) := by push_cast; ring
  rw [hp]
  split_ifs with h
  · exfalso
    rcases h with h | h
    · exact h1 (Complex.ofReal_injective (by rw [h]; push_cast; ring))
    · exact h2 (Complex.ofReal_injective (by rw [h]; push_cast; ring))
  · simp only [p4bxPsi]; push_cast; ring

private lemma p4bx_cosdiff (G : ℂ → ℂ) (hG : IsLogGamma G) (u : ℝ) (hu : 2 ≤ u) (τ L : ℝ)
    (hτ : th G (u:ℂ) = (τ:ℂ)) :
    |Real.cos (τ - L) - Real.cos (hardyPhase u - L)| ≤ 4/u := by
  have hexp := exp_I_th_ofReal G hG u
  rw [hτ] at hexp
  have e1 : Complex.exp (((τ-L:ℝ):ℂ)*Complex.I)
      - Complex.exp (((hardyPhase u - L:ℝ):ℂ)*Complex.I)
      = Complex.exp (((-L:ℝ):ℂ)*Complex.I)
        * (hardyGammaUnit u - Complex.exp ((hardyPhase u:ℂ)*Complex.I)) := by
    rw [← hexp, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    congr 2 <;> (push_cast; ring)
  have e2 : Real.cos (τ-L) - Real.cos (hardyPhase u - L)
      = (Complex.exp (((τ-L:ℝ):ℂ)*Complex.I)
      - Complex.exp (((hardyPhase u - L:ℝ):ℂ)*Complex.I)).re := by
    rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re]
  rw [e2]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [e1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact norm_hardyGammaUnit_sub_exp_le hu

private lemma p4bx_step (G : ℂ → ℂ) (hG : IsLogGamma G) (m : ℕ) (hm : 1000 ≤ m) (u : ℝ)
    (hu : 0 < u) (hx : |Real.sqrt (u/(2*Real.pi)) - m| ≤ 2/m) :
    ‖Yf G m (u:ℂ) - Yf G (m-1) (u:ℂ)‖ ≤ 700/((m:ℝ)*Real.sqrt m) := by
  have hm' : (1000:ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0:ℝ) < m := by linarith
  obtain ⟨x, hxd⟩ : ∃ x : ℝ, x = Real.sqrt (u/(2*Real.pi)) := ⟨_, rfl⟩
  rw [← hxd] at hx
  have hx0 : 0 ≤ x := by rw [hxd]; exact Real.sqrt_nonneg _
  have hux : u = 2*Real.pi*x^2 := by
    rw [hxd, Real.sq_sqrt (by positivity)]; field_simp
  have h2m : 2/(m:ℝ) ≤ 1/500 := by rw [div_le_div_iff₀ hmpos (by norm_num)]; linarith
  obtain ⟨hl, hr⟩ := abs_le.mp (hx.trans h2m)
  have hcast : ((m-1:ℕ):ℝ) = m - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d2
  have hum : (m:ℝ)^2 ≤ u := by
    rw [hux]
    have h1 : (m:ℝ) - 1 ≤ x := by linarith
    have h2 : ((m:ℝ)-1)^2 ≤ x^2 := pow_le_pow_left₀ (by linarith) h1 2
    nlinarith
  obtain ⟨τ, hτd⟩ : ∃ τ : ℝ, τ = (th G (u:ℂ)).re := ⟨_, rfl⟩
  have hτ : th G (u:ℂ) = (τ:ℂ) := by
    apply Complex.ext
    · simp [hτd]
    · simp [th_ofReal_im G hG u]
  have hc : |Real.cos (τ - u*Real.log m) - (-1)^m*Real.cos (Real.pi/8)| ≤ 304/(m:ℝ)^2 := by
    have h1 := p4bx_cosdiff G hG u (by nlinarith) τ (u*Real.log m) hτ
    have h2 := p4bx_phase m hm x hx
    rw [← hux] at h2
    have h3 : 4/u ≤ 4/(m:ℝ)^2 := by gcongr
    have h4 : (304:ℝ)/(m:ℝ)^2 = 4/(m:ℝ)^2 + 300/(m:ℝ)^2 := by ring
    rw [h4]
    exact (abs_sub_le _ _ _).trans (by linarith)
  have hcore := p4bx_core m hm x _ hx hc
  have hcos : Real.cos (2*Real.pi*(x-m)) ≠ 0 := by
    apply ne_of_gt
    apply Real.cos_pos_of_mem_Ioo
    have a1 := mul_nonneg Real.pi_pos.le (show 0 ≤ x - m + 1/500 by linarith)
    have a2 := mul_nonneg Real.pi_pos.le (show 0 ≤ 1/500 - (x - m) by linarith)
    constructor <;> nlinarith
  have hpsi := p4bx_psi_add (x-m) hcos
  have hR1 := p4bx_Rr m u hu.le (by rw [← hxd]; intro h; linarith)
    (by rw [← hxd]; intro h; linarith)
  have hR2 := p4bx_Rr (m-1) u hu.le (by rw [← hxd, hcast]; intro h; linarith)
    (by rw [← hxd, hcast]; intro h; linarith)
  rw [← hxd] at hR1 hR2
  have hsum : ∀ f : ℕ → ℂ,
      ∑ n ∈ Finset.Icc 1 m, f n = ∑ n ∈ Finset.Icc 1 (m-1), f n + f m := by
    intro f
    obtain ⟨n, rfl⟩ : ∃ n, m = n+1 := ⟨m-1, by omega⟩
    rw [Nat.add_sub_cancel, Finset.sum_Icc_succ_top (by omega)]
  have hsign : (-1:ℝ)^(m-1-1) = -(-1)^(m-1) := by
    obtain ⟨n, rfl⟩ : ∃ n, m = n+2 := ⟨m-2, by omega⟩
    rw [show n+2-1-1 = n by omega, show n+2-1 = n+1 by omega, pow_succ]; ring
  have hD : (-1)^(m-1) * (Real.sqrt x)⁻¹ * (2*Real.cos (2*Real.pi*(x-m)^2 - Real.pi/8))
      + 2*Real.cos (τ - u*Real.log m)/Real.sqrt m
      = (-1)^(m-1) * (Real.sqrt x)⁻¹ * p4bxPsi (x - m)
        - (-1)^(m-1-1) * (Real.sqrt x)⁻¹ * p4bxPsi (x - ((m-1:ℕ):ℝ))
        + 2*Real.cos (τ - u*Real.log m)/Real.sqrt m := by
    rw [hsign, hcast, show x - ((m:ℝ)-1) = (x-m)+1 by ring, ← hpsi]; ring
  have heq : Yf G m (u:ℂ) - Yf G (m-1) (u:ℂ)
      = (((-1)^(m-1) * (Real.sqrt x)⁻¹ * (2*Real.cos (2*Real.pi*(x-m)^2 - Real.pi/8))
      + 2*Real.cos (τ - u*Real.log m)/Real.sqrt m : ℝ):ℂ) := by
    rw [hD]; simp only [Yf]; rw [hsum, hR1, hR2, hτ]; push_cast; ring
  rw [heq, Complex.norm_real, Real.norm_eq_abs]
  exact hcore

private lemma p4bx_rpow (K : ℝ) (hK : 0 < K) : K^(-(3/2:ℝ)) = 1/(K*Real.sqrt K) := by
  rw [Real.rpow_neg hK.le, show (3/2:ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hK, Real.rpow_one,
    ← Real.sqrt_eq_rpow, one_div]

theorem boundary_shift : ∃ C : ℝ, 0 < C ∧ ∀ G : ℂ → ℂ, IsLogGamma G → ∀ (K N : ℕ), 1000 ≤ K →
    ∀ u : ℝ, ⌊Real.sqrt (u/(2*Real.pi))⌋₊ = N → (N + 1 = K ∨ N = K + 1) →
    2*Real.pi*(K:ℝ)^2 - 3 < u → u < 2*Real.pi*((K:ℝ)+1)^2 + 3 →
    ‖Yf G K (u:ℂ) - Yf G N (u:ℂ)‖ ≤ C*(K:ℝ)^(-(3/2:ℝ)) := by
  refine ⟨700, by norm_num, ?_⟩
  intro G hG K N hK u hfl hcase hlo hhi
  have hK' : (1000:ℝ) ≤ K := by exact_mod_cast hK
  have hKpos : (0:ℝ) < K := by linarith
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d2
  have hu : 0 < u := by nlinarith
  obtain ⟨x, hxd⟩ : ∃ x : ℝ, x = Real.sqrt (u/(2*Real.pi)) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hxd]; exact Real.sqrt_nonneg _
  have hux : u = 2*Real.pi*x^2 := by
    rw [hxd, Real.sq_sqrt (by positivity)]; field_simp
  rw [← hxd] at hfl
  obtain ⟨hf1, hf2⟩ := (Nat.floor_eq_iff hx0).mp hfl
  rw [p4bx_rpow K hKpos]
  rcases hcase with h | h
  · have hNK : (N:ℝ) + 1 = K := by exact_mod_cast h
    have hN : N = K - 1 := by omega
    obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 1/K := ⟨_, rfl⟩
    have hapos : 0 < a := by rw [ha]; positivity
    have haK : a * K = 1 := by rw [ha]; field_simp
    have ha1 : a ≤ 1/1000 := by
      rw [ha]; exact one_div_le_one_div_of_le (by norm_num) hK'
    have hxl : K - a < x := by
      by_contra hneg
      rw [not_lt] at hneg
      have h1 : x^2 ≤ ((K:ℝ)-a)^2 := pow_le_pow_left₀ hx0 hneg 2
      have h2 : ((K:ℝ)-a)^2 = (K:ℝ)^2 - 2 + a^2 := by linear_combination (-2) * haK
      have h3 : x^2 ≤ (K:ℝ)^2 - 1 := by nlinarith
      have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2*Real.pi by positivity)
      linarith
    have hxK : |Real.sqrt (u/(2*Real.pi)) - K| ≤ 2/K := by
      rw [← hxd, show 2/(K:ℝ) = 2*a by rw [ha]; ring, abs_le]
      constructor <;> linarith
    rw [hN]
    exact (p4bx_step G hG K hK u hu hxK).trans (le_of_eq (by ring))
  · have hNK : (N:ℝ) = K + 1 := by exact_mod_cast h
    obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 1/((K:ℝ)+1) := ⟨_, rfl⟩
    have hapos : 0 < a := by rw [ha]; positivity
    have haK : a * ((K:ℝ)+1) = 1 := by rw [ha]; field_simp
    have hxu : x < K + 1 + a := by
      by_contra hneg
      rw [not_lt] at hneg
      have h1 : ((K:ℝ)+1+a)^2 ≤ x^2 := pow_le_pow_left₀ (by positivity) hneg 2
      have h2 : ((K:ℝ)+1+a)^2 = ((K:ℝ)+1)^2 + 2 + a^2 := by linear_combination 2 * haK
      have h3 : ((K:ℝ)+1)^2 + 2 ≤ x^2 := by nlinarith
      have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2*Real.pi by positivity)
      linarith
    have hxK : |Real.sqrt (u/(2*Real.pi)) - ((K+1:ℕ):ℝ)| ≤ 2/((K+1:ℕ):ℝ) := by
      push_cast
      rw [← hxd, show 2/((K:ℝ)+1) = 2*a by rw [ha]; ring, abs_le]
      constructor <;> linarith
    have hstep := p4bx_step G hG (K+1) (by omega) u hu hxK
    rw [Nat.add_sub_cancel] at hstep
    rw [h, norm_sub_rev]
    refine hstep.trans ?_
    have hc : (K:ℝ) ≤ ((K+1:ℕ):ℝ) := by push_cast; linarith
    rw [mul_one_div]
    gcongr

end SM23

open AnalyticNumberTheory.RiemannZeta
namespace SM23

private lemma p5x_geom (K : ℕ) (t : ℝ) (ht : 0 < t)
    (hwin : ∀ u ∈ Set.Icc t (t+2*Real.sqrt t), ⌊Real.sqrt (u/(2*Real.pi))⌋₊ = K) :
    2*Real.pi*(K:ℝ)^2 ≤ t ∧ t + 2*Real.sqrt t < 2*Real.pi*((K:ℝ)+1)^2 := by
  have hpi := Real.pi_pos
  have hs : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
  have h1 := hwin t ⟨le_refl t, by linarith⟩
  have h2 := hwin (t+2*Real.sqrt t) ⟨by linarith, le_refl _⟩
  constructor
  · have h := Nat.floor_le (Real.sqrt_nonneg (t/(2*Real.pi)))
    rw [h1] at h
    have h' : (K:ℝ)^2 ≤ t/(2*Real.pi) := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg K) h 2
      rwa [Real.sq_sqrt (by positivity)] at this
    rw [le_div_iff₀ (by positivity)] at h'
    linarith
  · have h := Nat.lt_floor_add_one (Real.sqrt ((t+2*Real.sqrt t)/(2*Real.pi)))
    rw [h2] at h
    rw [Real.sqrt_lt' (by positivity)] at h
    rw [div_lt_iff₀ (by positivity)] at h
    linarith

private lemma p5x_floor (K N : ℕ) (u : ℝ) (hK : 1000 ≤ K)
    (h1 : 2*Real.pi*(K:ℝ)^2 - 1 ≤ u) (h2 : u < 2*Real.pi*((K:ℝ)+1)^2 + 1)
    (hN : ⌊Real.sqrt (u/(2*Real.pi))⌋₊ = N) : N = K ∨ (N + 1 = K ∨ N = K + 1) := by
  have hpi := Real.pi_gt_three
  have hK' : (1000:ℝ) ≤ K := by exact_mod_cast hK
  have hπK := mul_le_mul_of_nonneg_left hK' Real.pi_pos.le
  have hu : 0 ≤ u := by nlinarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt (u/(2*Real.pi)) := ⟨_, rfl⟩
  rw [← hs] at hN
  have hs0 : 0 ≤ s := by rw [hs]; exact Real.sqrt_nonneg _
  have hsq : 2*Real.pi*s^2 = u := by
    rw [hs, Real.sq_sqrt (by positivity)]; field_simp
  have ha : (N:ℝ) ≤ s := by rw [← hN]; exact Nat.floor_le hs0
  have hb : s < (N:ℝ)+1 := by rw [← hN]; exact Nat.lt_floor_add_one s
  have hlo : K ≤ N + 1 := by
    by_contra hc
    have hc' : N + 2 ≤ K := by omega
    have hc'' : (N:ℝ) + 2 ≤ K := by exact_mod_cast hc'
    have h3 : s ≤ (K:ℝ) - 1 := by linarith
    have h4 : s^2 ≤ ((K:ℝ)-1)^2 := pow_le_pow_left₀ hs0 h3 2
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0:ℝ) ≤ 2*Real.pi)
    nlinarith
  have hhi : N ≤ K + 1 := by
    by_contra hc
    have hc' : K + 2 ≤ N := by omega
    have hc'' : (K:ℝ) + 2 ≤ N := by exact_mod_cast hc'
    have h3 : (K:ℝ) + 2 ≤ s := by linarith
    have h4 : ((K:ℝ)+2)^2 ≤ s^2 := pow_le_pow_left₀ (by positivity) h3 2
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0:ℝ) ≤ 2*Real.pi)
    nlinarith
  omega

private lemma p5x_seven (K t : ℝ) (hK : 1000 ≤ K) (h : t ≤ 2*Real.pi*(K+1)^2) :
    t ≤ 7*K^2 := by
  have hpi := Real.pi_lt_d2
  have a : (K+1)^2 ≤ 1.1*K^2 := by nlinarith
  have b := mul_le_mul_of_nonneg_right hpi.le (sq_nonneg (K+1))
  nlinarith [sq_nonneg K]

private lemma p5x_log (K : ℝ) (hK : 1000 ≤ K) : 4 ≤ Real.log K := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have h1 : Real.exp 4 = Real.exp 1 ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp 1 ≤ 2.72 := by
    have := Real.exp_one_lt_d9; linarith
  have h3 : Real.exp 1 ^ 4 ≤ (2.72:ℝ)^4 := pow_le_pow_left₀ (Real.exp_pos 1).le h2 4
  rw [h1]
  refine h3.trans (le_trans ?_ hK)
  norm_num

private lemma p5x_rpow_u (t u : ℝ) (ht : 2 ≤ t) (hu : t - 1 ≤ u) :
    u^(-(3/4:ℝ)) ≤ 2*t^(-3/4:ℝ) := by
  have e : (-3/4:ℝ) = -(3/4:ℝ) := by norm_num
  rw [e]
  have h1 : t*(1/2) ≤ u := by linarith
  have h2 : u^(-(3/4:ℝ)) ≤ (t*(1/2))^(-(3/4:ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) h1 (by norm_num)
  rw [Real.mul_rpow (by linarith) (by norm_num)] at h2
  have h3 : ((1/2:ℝ))^(-(3/4:ℝ)) ≤ (1/2:ℝ)^(-1:ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
  have h4 : (1/2:ℝ)^(-1:ℝ) = 2 := by rw [Real.rpow_neg_one]; norm_num
  rw [h4] at h3
  have h5 : 0 ≤ t^(-(3/4:ℝ)) := Real.rpow_nonneg (by linarith) _
  nlinarith [mul_le_mul_of_nonneg_left h3 h5]

private lemma p5x_rpow_K (K t : ℝ) (hK : 1 ≤ K) (ht : 0 < t) (htK : t ≤ 7*K^2) :
    K^(-(3/2:ℝ)) ≤ 7*t^(-3/4:ℝ) := by
  have e : (-3/4:ℝ) = -(3/4:ℝ) := by norm_num
  rw [e]
  have h2 : (7*K^2)^(-(3/4:ℝ)) ≤ t^(-(3/4:ℝ)) :=
    Real.rpow_le_rpow_of_nonpos ht htK (by norm_num)
  rw [Real.mul_rpow (by norm_num) (by positivity)] at h2
  have h3 : (K^2)^(-(3/4:ℝ)) = K^(-(3/2:ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  rw [h3] at h2
  have h4 : (7:ℝ)^(-1:ℝ) ≤ (7:ℝ)^(-(3/4:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h5 : (7:ℝ)^(-1:ℝ) = 1/7 := by rw [Real.rpow_neg_one]; norm_num
  rw [h5] at h4
  have h6 : 0 ≤ K^(-(3/2:ℝ)) := Real.rpow_nonneg (by linarith) _
  nlinarith [mul_le_mul_of_nonneg_right h4 h6]

private lemma p5x_rpow_lo (K t : ℝ) (ht : 1 ≤ t) (htK : t ≤ 7*K^2) :
    1 ≤ 7*K^2*t^(-3/4:ℝ) := by
  have h1 : t^(-1:ℝ) ≤ t^(-3/4:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
  rw [Real.rpow_neg_one] at h1
  have h2 : 0 < t⁻¹ := by positivity
  have h3 : t*t⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  have h4 : t*t⁻¹ ≤ 7*K^2*t⁻¹ := mul_le_mul_of_nonneg_right htK h2.le
  have h5 : 7*K^2*t⁻¹ ≤ 7*K^2*t^(-3/4:ℝ) := mul_le_mul_of_nonneg_left h1 (by positivity)
  linarith

private lemma p5x_exp (D K M ε y : ℝ) (hlog : 4 ≤ Real.log K) (hKpos : 0 < K)
    (hR1 : 1 ≤ M/ε) (hR : M/ε ≤ max 1 D * K^6) (hy : |y| ≤ 1/Real.log K) :
    5*(|y|)*Real.log (M/ε) ≤ 5*(Real.log (max 1 D) + 6) := by
  have hm : 1 ≤ max 1 D := le_max_left _ _
  have hL : 0 ≤ Real.log (max 1 D) := Real.log_nonneg hm
  have h0 : 0 ≤ Real.log (M/ε) := Real.log_nonneg hR1
  have h1 : Real.log (M/ε) ≤ Real.log (max 1 D) + 6*Real.log K := by
    have := Real.log_le_log (by linarith) hR
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at this
    push_cast at this; linarith
  have h2 : |y| * Real.log (M/ε) ≤ (1/Real.log K) * (Real.log (max 1 D) + 6*Real.log K) :=
    mul_le_mul hy h1 h0 (by positivity)
  have hlk : Real.log K ≠ 0 := by linarith
  have h3 : (1/Real.log K) * (Real.log (max 1 D) + 6*Real.log K)
      = Real.log (max 1 D)/Real.log K + 6 := by field_simp
  have h4 : Real.log (max 1 D)/Real.log K ≤ Real.log (max 1 D) := div_le_self hL (by linarith)
  linarith

private lemma p5x_key : ∃ C : ℝ, 0 < C ∧ ∀ (K : ℕ) (t : ℝ), 1000 ≤ K → 0 < t →
    (∀ u ∈ Set.Icc t (t+2*Real.sqrt t), ⌊Real.sqrt (u/(2*Real.pi))⌋₊ = K) →
    ∀ G : ℂ → ℂ, IsLogGamma G →
    ∀ z : ℂ, t ≤ z.re → z.re ≤ t+2*Real.sqrt t → |z.im| ≤ 1/Real.log K →
    AnalyticAt ℂ (Zf G) z ∧ AnalyticAt ℂ (Yf G K) z ∧
      ‖Zf G z - Yf G K z‖ ≤ C*t^(-3/4:ℝ) := by
  obtain ⟨A, hA, hap⟩ := apriori
  obtain ⟨C₁, hC₁, hra⟩ := real_axis
  obtain ⟨C₂, hC₂, hbs⟩ := boundary_shift
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2*C₁ + 7*C₂ := ⟨_, rfl⟩
  have hcpos : 0 < c := by rw [hc]; positivity
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 14*A/c := ⟨_, rfl⟩
  have hDc : D*c = 14*A := by rw [hD]; field_simp
  refine ⟨c*Real.exp (5*(Real.log (max 1 D) + 6)), by positivity, ?_⟩
  intro K t hK ht hwin G hG z hz1 hz2 hz3
  have hK' : (1000:ℝ) ≤ K := by exact_mod_cast hK
  have hpi3 := Real.pi_gt_three
  obtain ⟨hg1, hg2⟩ := p5x_geom K t ht hwin
  have hsq : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
  have ht1 : 6000000 ≤ t := by nlinarith
  have ht7 : t ≤ 7*(K:ℝ)^2 := p5x_seven K t hK' (by linarith)
  have hlog : 4 ≤ Real.log K := p5x_log K hK'
  have hy4 : |z.im| ≤ 1/4 := by
    refine hz3.trans ?_
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hdom : ∀ w : ℂ, |w.re - z.re| < 2 → |w.im| < 1/3 → w ∈ Dom K ∧ 0 < w.re := by
    intro w hw1 hw2
    rw [abs_lt] at hw1
    exact ⟨⟨by linarith, by linarith, hw2⟩, by linarith⟩
  have hzdom := hdom z (by simp) (by linarith)
  have hZa := analyticAt_Zf G hG z hzdom.2 (by linarith)
  have hYa := analyticAt_Yf G hG K hK z hzdom.1
  refine ⟨hZa, hYa, ?_⟩
  have hfd : DifferentiableOn ℂ (fun w : ℂ => Zf G w - Yf G K w)
      {w : ℂ | |w.re - z.re| < 2 ∧ |w.im| < 1/3} := by
    intro w hw
    obtain ⟨hw1, hw2⟩ := hdom w hw.1 hw.2
    have hw3 : |w.im| < 1/3 := hw.2
    exact ((analyticAt_Zf G hG w hw2 (by linarith)).differentiableAt.sub
      (analyticAt_Yf G hG K hK w hw1).differentiableAt).differentiableWithinAt
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = t^(-3/4:ℝ) := ⟨_, rfl⟩
  rw [← hr]
  have hrpos : 0 < r := by rw [hr]; exact Real.rpow_pos_of_pos ht _
  have hεpos : 0 < c*r := by positivity
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = max (2*A*(K:ℝ)^4) (c*r) := ⟨_, rfl⟩
  have hεM : c*r ≤ M := by rw [hM]; exact le_max_right _ _
  have hbox : ∀ w : ℂ, |w.re - z.re| ≤ 1 → |w.im| ≤ 1/4 →
      ‖(fun w : ℂ => Zf G w - Yf G K w) w‖ ≤ M := by
    intro w hw1 hw2
    obtain ⟨hwd, _⟩ := hdom w (by linarith) (by linarith)
    obtain ⟨ha, hb⟩ := hap K hK G hG w hwd
    calc ‖Zf G w - Yf G K w‖ ≤ ‖Zf G w‖ + ‖Yf G K w‖ := norm_sub_le _ _
      _ ≤ 2*A*(K:ℝ)^4 := by linarith
      _ ≤ M := by rw [hM]; exact le_max_left _ _
  have hreal : ∀ u : ℝ, |u - z.re| ≤ 1 →
      ‖(fun w : ℂ => Zf G w - Yf G K w) (u:ℂ)‖ ≤ c*r := by
    intro u hu
    rw [abs_le] at hu
    have hu8 : 8*Real.pi ≤ u := by nlinarith [Real.pi_lt_d2]
    have hur : u^(-(3/4:ℝ)) ≤ 2*r := by
      rw [hr]; exact p5x_rpow_u t u (by linarith) (by linarith)
    have hKr : (K:ℝ)^(-(3/2:ℝ)) ≤ 7*r := by
      rw [hr]; exact p5x_rpow_K K t (by linarith) ht ht7
    obtain ⟨N, hN⟩ : ∃ N : ℕ, ⌊Real.sqrt (u/(2*Real.pi))⌋₊ = N := ⟨_, rfl⟩
    have h1 := hra G hG u hu8 N hN
    have h1' := mul_le_mul_of_nonneg_left hur hC₁.le
    have hC₂r : 0 < C₂*r := mul_pos hC₂ hrpos
    show ‖Zf G (u:ℂ) - Yf G K (u:ℂ)‖ ≤ c*r
    rcases p5x_floor K N u hK (by linarith) (by linarith) hN with h | h
    · subst h
      rw [hc]; linarith
    · have h2 := hbs G hG K N hK u hN h (by linarith) (by linarith)
      have h2' := mul_le_mul_of_nonneg_left hKr hC₂.le
      have e : Zf G (u:ℂ) - Yf G K (u:ℂ)
          = (Zf G (u:ℂ) - Yf G N (u:ℂ)) - (Yf G K (u:ℂ) - Yf G N (u:ℂ)) := by ring
      have h3 := norm_sub_le (Zf G (u:ℂ) - Yf G N (u:ℂ)) (Yf G K (u:ℂ) - Yf G N (u:ℂ))
      rw [e, hc]; linarith
  have key : ‖Zf G ((z.re:ℂ) + (z.im:ℂ)*Complex.I) - Yf G K ((z.re:ℂ) + (z.im:ℂ)*Complex.I)‖
      ≤ (c*r) * Real.exp (5*(|z.im|)*Real.log (M/(c*r))) :=
    strip_bound (fun w : ℂ => Zf G w - Yf G K w) z.re (c*r) M hεpos hεM hfd hbox hreal z.im hy4
  rw [Complex.re_add_im] at key
  have hKpos : (0:ℝ) < K := by linarith
  have hR1 : 1 ≤ M/(c*r) := by rw [le_div_iff₀ hεpos]; linarith
  have hm1 : 1 ≤ max 1 D := le_max_left _ _
  have hK6 : (1:ℝ) ≤ (K:ℝ)^6 := one_le_pow₀ (by linarith)
  have hR : M/(c*r) ≤ max 1 D * (K:ℝ)^6 := by
    rw [div_le_iff₀ hεpos, hM]
    refine max_le ?_ ?_
    · have hlo := p5x_rpow_lo K t (by linarith) ht7
      rw [← hr] at hlo
      have hAK : 0 ≤ 2*A*(K:ℝ)^4 := by positivity
      have h1 : 2*A*(K:ℝ)^4 ≤ 2*A*(K:ℝ)^4*(7*(K:ℝ)^2*r) := le_mul_of_one_le_right hAK hlo
      have h2 : 2*A*(K:ℝ)^4*(7*(K:ℝ)^2*r) = D*(K:ℝ)^6*(c*r) := by
        have : D*(K:ℝ)^6*(c*r) = (D*c)*((K:ℝ)^6*r) := by ring
        rw [this, hDc]; ring
      have h3 : D*(K:ℝ)^6*(c*r) ≤ max 1 D*(K:ℝ)^6*(c*r) := by
        have : D ≤ max 1 D := le_max_right _ _
        gcongr
      linarith
    · have : 1 ≤ max 1 D * (K:ℝ)^6 := one_le_mul_of_one_le_of_one_le hm1 hK6
      exact le_mul_of_one_le_left hεpos.le this
  have hE := p5x_exp D K M (c*r) z.im hlog hKpos hR1 hR hz3
  have hexp := Real.exp_le_exp.mpr hE
  calc ‖Zf G z - Yf G K z‖ ≤ (c*r) * Real.exp (5*(|z.im|)*Real.log (M/(c*r))) := key
    _ ≤ (c*r) * Real.exp (5*(Real.log (max 1 D) + 6)) := mul_le_mul_of_nonneg_left hexp hεpos.le
    _ = c*Real.exp (5*(Real.log (max 1 D) + 6))*r := by ring

end SM23

theorem Conjectures.TriangleLogSaving.SM23 : (∃ C : ℝ, 0 < C ∧ ∃ K₀ : ℕ, 100 ≤ K₀ ∧ ∀ (K : ℕ) (t : ℝ), K₀ ≤ K → 0 < t →
let l := 2*Real.sqrt t
let b := Real.log K
(∀ u ∈ Set.Icc t (t+l), ⌊Real.sqrt (u/(2*Real.pi))⌋₊ = K) →
∀ G : ℂ → ℂ, G (1/4) = (Real.log ‖Complex.Gamma (1/4)‖:ℂ) →
(∀ w : ℂ, 0 < w.re → DifferentiableAt ℂ G w ∧ Complex.exp (G w) = Complex.Gamma w) →
let θ : ℂ → ℂ := fun z => (G (1/4+Complex.I*z/2)-G (1/4-Complex.I*z/2))/(2*Complex.I)
  - z*(Real.log Real.pi:ℂ)/2
let R : ℂ → ℂ := fun z =>
  let y := z/(2*(Real.pi:ℂ))
  let p := y^(1/2:ℂ)-(K:ℂ)
  let C₀ := if p = 1/4 ∨ p = 3/4 then (1/2:ℂ) else
    Complex.cos (2*(Real.pi:ℂ)*(p^2-p-1/16))/Complex.cos (2*(Real.pi:ℂ)*p)
  (-1:ℂ)^(K-1)*y^(-1/4:ℂ)*C₀
let Z : ℂ → ℂ := fun z => Complex.exp (Complex.I*θ z)*riemannZeta (1/2+Complex.I*z)
let Y : ℂ → ℂ := fun z => R z +
  ∑ n ∈ Finset.Icc 1 K, 2*Complex.cos (θ z-z*(Real.log n:ℂ))/(Real.sqrt n:ℂ)
∀ z : ℂ, t ≤ z.re → z.re ≤ t+l → |z.im| ≤ 1/b →
  AnalyticAt ℂ Z z ∧ AnalyticAt ℂ Y z ∧ ‖Z z-Y z‖ ≤ C*t^(-3/4:ℝ)) := by
  have key : ∃ C : ℝ, 0 < C ∧ ∀ (K : ℕ) (t : ℝ), 1000 ≤ K → 0 < t →
      (∀ u ∈ Set.Icc t (t+2*Real.sqrt t), ⌊Real.sqrt (u/(2*Real.pi))⌋₊ = K) →
      ∀ G : ℂ → ℂ, SM23.IsLogGamma G →
      ∀ z : ℂ, t ≤ z.re → z.re ≤ t+2*Real.sqrt t → |z.im| ≤ 1/Real.log K →
      AnalyticAt ℂ (SM23.Zf G) z ∧ AnalyticAt ℂ (SM23.Yf G K) z ∧
        ‖SM23.Zf G z - SM23.Yf G K z‖ ≤ C*t^(-3/4:ℝ) := SM23.p5x_key
  obtain ⟨C, hC, h⟩ := key
  refine ⟨C, hC, 1000, by norm_num, ?_⟩
  intro K t hK ht l b hwin G hG1 hG2 θ R Z Y z h1 h2 h3
  exact h K t hK ht hwin G ⟨hG1, hG2⟩ z h1 h2 h3

