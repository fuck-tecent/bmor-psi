import Mathlib.NumberTheory.ModularForms.Discriminant
import Conjectures.QuantumProblems.SicAllDimensions.P010
import Conjectures.QuantumProblems.SicAllDimensions.P016
import Conjectures.QuantumProblems.SicAllDimensions.P024
import Conjectures.QuantumProblems.SicAllDimensions.P035
import Conjectures.QuantumProblems.SicAllDimensions.P039
import Conjectures.QuantumProblems.SicAllDimensions.P043
import Conjectures.QuantumProblems.SicAllDimensions.P044
import Conjectures.QuantumProblems.SicAllDimensions.P045

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open Filter
open scoped MatrixGroups
namespace SIC
private lemma eta_add_intCast (z : ℂ) (b : ℤ) :
    ModularForm.eta (z + b) =
      Complex.exp (Real.pi * Complex.I / 12 * (b : ℂ)) * ModularForm.eta z := by
  have hq : Function.Periodic.qParam 24 (z + b) =
      Complex.exp (Real.pi * Complex.I / 12 * (b : ℂ)) * Function.Periodic.qParam 24 z := by
    simp only [Function.Periodic.qParam]
    calc
      _ = Complex.exp (Real.pi * Complex.I / 12 * (b : ℂ) +
          2 * Real.pi * Complex.I * z / 24) := by
            congr 1
            norm_num
            ring
      _ = _ := by rw [Complex.exp_add]; simp only [Complex.ofReal_ofNat]
  unfold ModularForm.eta
  rw [hq, mul_assoc]
  apply congrArg (fun w : ℂ =>
    Complex.exp (Real.pi * Complex.I / 12 * (b : ℂ)) *
      (Function.Periodic.qParam 24 z * w))
  apply tprod_congr
  intro n
  apply congrArg (fun w : ℂ => 1 - w)
  rw [ModularForm.eta_q_eq_cexp, ModularForm.eta_q_eq_cexp]
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (n + 1) * (z + (b : ℂ)) =
    2 * (Real.pi : ℂ) * Complex.I * (n + 1) * z +
      ((b * (n + 1) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
private lemma sqrt_I_inv_eq_exp :
    (Complex.sqrt Complex.I)⁻¹ =
      Complex.exp (Real.pi * Complex.I / 12 * (-3 : ℂ)) := by
  rw [sqrt_eq_exp Complex.I_ne_zero, Complex.log_I, ← Complex.exp_neg]
  congr 1
  ring
private lemma flt_hjStep_complex (M : SL(2, ℤ)) (τ : ℂ) (hτ : 0 < τ.im) :
    flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ =
      -1 / flt ((hjStep M).2 : (Matrix (Fin 2) (Fin 2) ℤ)) τ + (hjStep M).1 := by
  have hden : fltDenominator ((hjStep M).2 : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0 :=
    fltDenominator_ne_zero_of_im_ne_zero (hjStep M).2 hτ.ne'
  have hSMden : fltDenominator
      ((ModularGroup.S : (Matrix (Fin 2) (Fin 2) ℤ)) * ((hjStep M).2 : (Matrix (Fin 2) (Fin 2) ℤ))) τ ≠ 0 := by
    change fltDenominator
      ((ModularGroup.S * (hjStep M).2 : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) τ ≠ 0
    exact fltDenominator_ne_zero_of_im_ne_zero _ hτ.ne'
  rw [hjStep_reconstruct_coe M, flt_mul _ _ τ hSMden,
    flt_T_zpow, flt_mul _ _ τ hden, flt_S]
private lemma eta_hjStep (M : SL(2, ℤ)) (τ : ℂ) (hτ : 0 < τ.im) :
    ModularForm.eta (flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) τ) =
      Complex.exp (Real.pi * Complex.I / 12 * (((hjStep M).1 - 3 : ℤ) : ℂ)) *
        Complex.sqrt (flt ((hjStep M).2 : (Matrix (Fin 2) (Fin 2) ℤ)) τ) *
          ModularForm.eta (flt ((hjStep M).2 : (Matrix (Fin 2) (Fin 2) ℤ)) τ) := by
  rw [flt_hjStep_complex M τ hτ, eta_add_intCast]
  have hs := ModularForm.eta_comp_eq_csqrt_I_inv
    (flt_im_pos (hjStep M).2 hτ)
  simp only [Function.comp_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] at hs
  have hphase : Complex.exp (Real.pi * Complex.I / 12 * ((hjStep M).1 : ℂ)) *
      Complex.exp (Real.pi * Complex.I / 12 * (-3 : ℂ)) =
      Complex.exp (Real.pi * Complex.I / 12 * (((hjStep M).1 - 3 : ℤ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hs, sqrt_I_inv_eq_exp, ← mul_assoc, hphase]
  ring
private lemma tendsto_eta_word_terminal {ι : Type*} {l : Filter ι} (tauSeq : ι → ℂ)
    {α : ℝ} {M : SL(2, ℤ)} (h0 : 0 ≤ M 1 0) (hz : M 1 0 = 0)
    (hjac : 0 < fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) α)
    (him : ∀ᶠ k in l, 0 < (tauSeq k).im) :
    Tendsto (fun k => ModularForm.eta (flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)) /
      ModularForm.eta (tauSeq k)) l
      (nhds (Complex.exp (Real.pi * Complex.I / 12 * (wordRademacher M h0 : ℂ)) *
        ((Real.sqrt (fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) α) : ℝ) : ℂ))) := by
  have hM : M = ModularGroup.T ^ (M 0 1) :=
    eq_T_zpow_of_lowerLeft_eq_zero M hz (topLeft_pos_of_lowerLeft_eq_zero hjac hz)
  rw [fltDenominator_eq_one_of_lowerLeft_eq_zero hz hjac,
    wordRademacher_of_lowerLeft_eq_zero M h0 hz]
  simp only [Real.sqrt_one, Complex.ofReal_one, mul_one]
  apply tendsto_const_nhds.congr'
  filter_upwards [him] with k hk
  have hF : flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k) = tauSeq k + (M 0 1 : ℂ) := by
    conv_lhs => rw [hM]
    exact flt_T_zpow (M 0 1) (tauSeq k)
  rw [hF, eta_add_intCast]
  exact (mul_div_cancel_right₀ _ (ModularForm.eta_ne_zero hk)).symm
private lemma tendsto_sqrt_flt_of_pos {ι : Type*} {l : Filter ι} (tauSeq : ι → ℂ)
    {α : ℝ} {N : SL(2, ℤ)}
    (hperiod : 0 < flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) α)
    (hjacN : 0 < fltDenominator (N : (Matrix (Fin 2) (Fin 2) ℤ)) α)
    (htauT : Tendsto tauSeq l (nhds (α : ℂ))) :
    Tendsto (fun k => Complex.sqrt (flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k))) l
      (nhds ((Real.sqrt (flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) α) : ℝ) : ℂ)) := by
  have hdenNC : fltDenominator (N : (Matrix (Fin 2) (Fin 2) ℤ)) (α : ℂ) ≠ 0 := by
    rw [← ofReal_fltDenominator]
    exact_mod_cast hjacN.ne'
  have htauN : Tendsto (fun k => flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)) l
      (nhds ((flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) α : ℝ) : ℂ)) := by
    rw [ofReal_flt]
    exact flt_tendsto (N : (Matrix (Fin 2) (Fin 2) ℤ)) htauT hdenNC
  have hcont : ContinuousAt Complex.sqrt ((flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) α : ℝ) : ℂ) :=
    Complex.continuousAt_sqrt (Or.inl (by
      rw [Complex.ofReal_re]
      exact hperiod.le))
  have h := hcont.tendsto.comp htauN
  have hsqrt_eq : Complex.sqrt (((flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) α : ℝ) : ℂ)) =
      ((Real.sqrt (flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) α) : ℝ) : ℂ) := by
    rw [Complex.sqrt_of_nonneg (by exact_mod_cast hperiod.le)]
    simp only [Complex.ofReal_re]
  simpa only [Function.comp_def, hsqrt_eq] using h
private lemma eta_word_step_constant {M N : SL(2, ℤ)} {α : ℝ}
    (hα : Irrational α) (h0 : 0 ≤ M 1 0) (hz : M 1 0 ≠ 0)
    (hN : (hjStep M).2 = N) (h0N : 0 ≤ N 1 0)
    (hperiod : 0 < flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) α) :
    (Complex.exp (Real.pi * Complex.I / 12 * (((hjStep M).1 - 3 : ℤ) : ℂ)) *
      ((Real.sqrt (flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) α) : ℝ) : ℂ)) *
        (Complex.exp (Real.pi * Complex.I / 12 * (wordRademacher N h0N : ℂ)) *
          ((Real.sqrt (fltDenominator (N : (Matrix (Fin 2) (Fin 2) ℤ)) α) : ℝ) : ℂ)) =
    Complex.exp (Real.pi * Complex.I / 12 * (wordRademacher M h0 : ℂ)) *
      ((Real.sqrt (fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) α) : ℝ) : ℂ) := by
  have hphase :
      Complex.exp (Real.pi * Complex.I / 12 * (((hjStep M).1 - 3 : ℤ) : ℂ)) *
        Complex.exp (Real.pi * Complex.I / 12 * (wordRademacher N h0N : ℂ)) =
      Complex.exp (Real.pi * Complex.I / 12 * (wordRademacher M h0 : ℂ)) := by
    rw [wordRademacher_step h0 hz hN h0N, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hsqrtprod :
      ((Real.sqrt (flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) α) : ℝ) : ℂ) *
          ((Real.sqrt (fltDenominator (N : (Matrix (Fin 2) (Fin 2) ℤ)) α) : ℝ) : ℂ) =
      ((Real.sqrt (fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) α) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul hperiod.le,
      fltDenominator_hjStep M α hα, hN]
  calc
    _ = (Complex.exp (Real.pi * Complex.I / 12 * (((hjStep M).1 - 3 : ℤ) : ℂ)) *
          Complex.exp (Real.pi * Complex.I / 12 * (wordRademacher N h0N : ℂ))) *
          (((Real.sqrt (flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) α) : ℝ) : ℂ) *
            ((Real.sqrt (fltDenominator (N : (Matrix (Fin 2) (Fin 2) ℤ)) α) : ℝ) : ℂ)) := by ring
    _ = _ := by rw [hphase, hsqrtprod]
private theorem tendsto_eta_word_step {ι : Type*} {l : Filter ι} (tauSeq : ι → ℂ)
    {α : ℝ} {M N : SL(2, ℤ)} (hN : (hjStep M).2 = N)
    (hperiod : 0 < flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) α)
    (hjacN : 0 < fltDenominator (N : (Matrix (Fin 2) (Fin 2) ℤ)) α)
    (htauT : Tendsto tauSeq l (nhds (α : ℂ))) (him : ∀ᶠ k in l, 0 < (tauSeq k).im)
    {L : ℂ} (hlimN : Tendsto (fun k => ModularForm.eta (flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)) /
      ModularForm.eta (tauSeq k)) l (nhds L)) :
    Tendsto (fun k => ModularForm.eta (flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)) /
      ModularForm.eta (tauSeq k)) l
      (nhds ((Complex.exp (Real.pi * Complex.I / 12 * (((hjStep M).1 - 3 : ℤ) : ℂ)) *
        ((Real.sqrt (flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) α) : ℝ) : ℂ)) * L)) := by
  have hsqrt := tendsto_sqrt_flt_of_pos tauSeq hperiod hjacN htauT
  have hlimit : Tendsto (fun k =>
      (Complex.exp (Real.pi * Complex.I / 12 * (((hjStep M).1 - 3 : ℤ) : ℂ)) *
        Complex.sqrt (flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k))) *
        (ModularForm.eta (flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)) /
          ModularForm.eta (tauSeq k))) l
      (nhds ((Complex.exp (Real.pi * Complex.I / 12 * (((hjStep M).1 - 3 : ℤ) : ℂ)) *
        ((Real.sqrt (flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) α) : ℝ) : ℂ)) * L)) :=
    (tendsto_const_nhds.mul hsqrt).mul hlimN
  have hpoint : ∀ᶠ k in l,
      ModularForm.eta (flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)) /
        ModularForm.eta (tauSeq k) =
      (Complex.exp (Real.pi * Complex.I / 12 * (((hjStep M).1 - 3 : ℤ) : ℂ)) *
        Complex.sqrt (flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k))) *
        (ModularForm.eta (flt (N : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)) /
          ModularForm.eta (tauSeq k)) := by
    filter_upwards [him] with k hk
    rw [← hN, eta_hjStep M (tauSeq k) hk]
    ring
  exact hlimit.congr' (hpoint.mono (fun _ h => h.symm))
private theorem tendsto_eta_word_aux {ι : Type*} {l : Filter ι} (tauSeq : ι → ℂ)
    {α : ℝ} (hα : Irrational α) (htauT : Tendsto tauSeq l (nhds (α : ℂ)))
    (him : ∀ᶠ k in l, 0 < (tauSeq k).im) :
    ∀ (n : ℕ) (M : SL(2, ℤ)) (h0 : 0 ≤ M 1 0), (M 1 0).toNat ≤ n →
      (hjac : 0 < fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) α) →
      Tendsto (fun k => ModularForm.eta (flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)) /
        ModularForm.eta (tauSeq k)) l
        (nhds (Complex.exp (Real.pi * Complex.I / 12 * (wordRademacher M h0 : ℂ)) *
          ((Real.sqrt (fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) α) : ℝ) : ℂ))) := by
  intro n
  induction n with
  | zero =>
      intro M h0 hn hjac
      have hz : M 1 0 = 0 := by omega
      exact tendsto_eta_word_terminal tauSeq h0 hz hjac him
  | succ n ih =>
      intro M h0 hn hjac
      by_cases hz : M 1 0 = 0
      · exact tendsto_eta_word_terminal tauSeq h0 hz hjac him
      have hc : 0 < M 1 0 := h0.lt_of_ne (Ne.symm hz)
      let N := (hjStep M).2
      have hN : (hjStep M).2 = N := rfl
      have h0N : 0 ≤ N 1 0 := by
        rw [← hN, hjStep_snd_lowerLeft]
        exact Int.emod_nonneg _ hc.ne'
      have hltN : N 1 0 < M 1 0 := by
        rw [← hN, hjStep_snd_lowerLeft]
        exact Int.emod_lt_of_pos _ hc
      have hmeas : (N 1 0).toNat ≤ n := by omega
      obtain ⟨hperiod, hjacN⟩ :=
        flt_and_fltDenominator_pos_of_hjStep M α hα hc hjac
      rw [hN] at hperiod hjacN
      have hlimN := ih N h0N hmeas hjacN
      have hstep := tendsto_eta_word_step tauSeq hN hperiod hjacN htauT him hlimN
      rw [← eta_word_step_constant hα h0 hz hN h0N hperiod]
      exact hstep
theorem tendsto_eta_word {ι : Type*} {l : Filter ι}
    (tauSeq : ι → ℂ) {α : ℝ} {M : SL(2, ℤ)} (hα : Irrational α)
    (h0 : 0 ≤ M 1 0) (hjac : 0 < fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) α)
    (htauT : Tendsto tauSeq l (nhds (α : ℂ)))
    (him : ∀ᶠ k in l, 0 < (tauSeq k).im) :
    Tendsto (fun k => ModularForm.eta (flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)) /
      ModularForm.eta (tauSeq k)) l
      (nhds (Complex.exp (Real.pi * Complex.I / 12 * (wordRademacher M h0 : ℂ)) *
        ((Real.sqrt (fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) α) : ℝ) : ℂ))) :=
  tendsto_eta_word_aux tauSeq hα htauT him (M 1 0).toNat M h0 le_rfl hjac
private theorem tendsto_eta_word_fixed {ι : Type*} {l : Filter ι} (tauSeq : ι → ℂ)
    {α : ℝ} {M : SL(2, ℤ)} (hα : Irrational α) (h0 : 0 ≤ M 1 0)
    (hjac : 0 < fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) α)
    (hfix : flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) α = α)
    (htauT : Tendsto tauSeq l (nhds (α : ℂ)))
    (him : ∀ᶠ k in l, 0 < (tauSeq k).im) :
    Tendsto (fun k => ModularForm.eta (flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)) /
      ModularForm.eta (tauSeq k)) l
      (nhds (etaMultiplier M * ((Real.sqrt (fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) α) : ℝ) : ℂ))) := by
  have hlim := tendsto_eta_word tauSeq hα h0 hjac htauT him
  have hw := wordRademacher_eq_rademacherInvariant M h0
    (fun hz => topLeft_pos_of_lowerLeft_eq_zero hjac hz)
    (trace_pos_of_flt_eq_self hfix hjac)
  have hExp : Complex.exp (Real.pi * Complex.I / 12 * (wordRademacher M h0 : ℂ)) =
      etaMultiplier M := by
    rw [etaMultiplier]
    congr 1
    congr 1
    exact_mod_cast hw
  simpa only [hExp] using hlim
private lemma eta_inv_constant {M : SL(2, ℤ)} {α : ℝ}
    (hjac : 0 < fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) α)
    (hfix : flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) α = α) :
    (etaMultiplier M⁻¹ *
      ((Real.sqrt (fltDenominator ((M⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) α) : ℝ) : ℂ))⁻¹ =
      etaMultiplier M * ((Real.sqrt (fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) α) : ℝ) : ℂ) := by
  have hJ : fltDenominator ((M⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) α =
      (fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) α)⁻¹ :=
    eq_inv_of_mul_eq_one_left
      (fltDenominator_inv_mul_self_of_flt_eq_self hjac.ne' hfix)
  have hμ : etaMultiplier M⁻¹ = (etaMultiplier M)⁻¹ := by
    unfold etaMultiplier
    rw [rademacherInvariant_inv, Rat.cast_neg, ← Complex.exp_neg]
    congr 1
    ring
  rw [hμ, hJ, Real.sqrt_inv]
  simp only [Complex.ofReal_inv, mul_inv_rev, inv_inv]
  ring
private theorem tendsto_eta_negative {ι : Type*} {l : Filter ι} (tauSeq : ι → ℂ)
    {α : ℝ} {M : SL(2, ℤ)} (hα : Irrational α)
    (hjac : 0 < fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) α)
    (hfix : flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) α = α) (hneg : M 1 0 < 0)
    (htauT : Tendsto tauSeq l (nhds (α : ℂ)))
    (him : ∀ᶠ k in l, 0 < (tauSeq k).im) :
    Tendsto (fun k => ModularForm.eta (flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)) /
      ModularForm.eta (tauSeq k)) l
      (nhds (etaMultiplier M * ((Real.sqrt (fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) α) : ℝ) : ℂ))) := by
  have h0inv : 0 ≤ (M⁻¹) 1 0 := by rw [SL2Z.lowerLeft_inv]; omega
  have hfixinv := flt_inv_of_flt_eq_self hjac.ne' hfix
  have hJ : fltDenominator ((M⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) α =
      (fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) α)⁻¹ :=
    eq_inv_of_mul_eq_one_left
      (fltDenominator_inv_mul_self_of_flt_eq_self hjac.ne' hfix)
  have hjacinv : 0 < fltDenominator ((M⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) α := by
    rw [hJ]
    exact inv_pos.mpr hjac
  have hdenC : fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) (α : ℂ) ≠ 0 := by
    rw [← ofReal_fltDenominator]
    exact_mod_cast hjac.ne'
  have htauT' : Tendsto (fun k => flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)) l
      (nhds (α : ℂ)) := by
    convert flt_tendsto (M : (Matrix (Fin 2) (Fin 2) ℤ)) htauT hdenC using 1
    rw [← ofReal_flt, hfix]
  have him' : ∀ᶠ k in l, 0 < (flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)).im := by
    filter_upwards [him] with k hk
    exact flt_im_pos M hk
  have hlimInv := tendsto_eta_word_fixed
    (fun k => flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)) hα h0inv hjacinv hfixinv htauT' him'
  rw [← eta_inv_constant hjac hfix]
  apply (hlimInv.inv₀ (by
    exact mul_ne_zero (etaMultiplier_ne_zero _) (by
      exact_mod_cast (Real.sqrt_pos.mpr hjacinv).ne'))).congr'
  filter_upwards [him] with k hk
  rw [flt_inv_flt M (tauSeq k)
    (fltDenominator_ne_zero_of_im_ne_zero M hk.ne'), inv_div]
theorem tendsto_eta_flt_div_eta {ι : Type*} {l : Filter ι} (tauSeq : ι → ℂ) {α : ℝ}
    {M : SL(2, ℤ)} (hα : Irrational α) (hjac : 0 < fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) α)
    (hfix : flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) α = α) (htauT : Tendsto tauSeq l (nhds (α : ℂ)))
    (him : ∀ᶠ k in l, 0 < (tauSeq k).im) :
    Tendsto (fun k => ModularForm.eta (flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)) /
        ModularForm.eta (tauSeq k)) l
      (nhds (etaMultiplier M * ((Real.sqrt (fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) α) : ℝ) : ℂ))) := by
  by_cases h0 : 0 ≤ M 1 0
  · exact tendsto_eta_word_fixed tauSeq hα h0 hjac hfix htauT him
  · exact tendsto_eta_negative tauSeq hα hjac hfix (lt_of_not_ge h0) htauT him
private lemma sfPeriodProduct_split {r : Fin 2 → ℚ} (hr : IsIntegralIndex r)
    {k : ℕ} (hk : (r 1).num = (k : ℤ) + 1) (τ : ℂ) (hτ : 0 < τ.im) :
    qPochhammerFin (k : ℤ) τ τ * sfPeriodProduct r τ = qPochhammer τ τ := by
  have harg : fracSymplecticFormRat r τ = τ + (k : ℂ) * τ - ((r 0).num : ℂ) := by
    rw [fracSymplecticFormRat_of_isIntegralIndex hr τ, hk]
    push_cast
    ring
  have hshift : qPochhammer (fracSymplecticFormRat r τ) τ =
      qPochhammer (τ + (k : ℂ) * τ) τ := by
    rw [harg, sub_eq_add_neg]
    simpa only [Int.cast_neg] using
      qPochhammer_add_intCast (τ + (k : ℂ) * τ) τ (-(r 0).num)
  rw [sfPeriodProduct, hshift]
  exact qPochhammerFin_natCast_mul_qPochhammer_add k τ τ hτ
private lemma finite_eta_ne_zero (k : ℕ) {α : ℝ} (hα : Irrational α) :
    qPochhammerFin (k : ℤ) (α : ℂ) (α : ℂ) ≠ 0 := by
  apply qPochhammerFin_ne_zero_of_forall_ne_int (k : ℤ) α α
  intro j hj m
  have hjpos : (j + 1 : ℤ) ≠ 0 := by rcases hj with ⟨hj0, _⟩ | ⟨_, hjneg⟩ <;> omega
  have hirr : Irrational (((j + 1 : ℤ) : ℝ) * α) :=
    irrational_intCast_mul_iff.mpr ⟨hjpos, hα⟩
  have hne := hirr.ne_int m
  convert hne using 1
  push_cast
  ring
private lemma sfPeriodProduct_ratio_eq_eta {r : Fin 2 → ℚ} (hr : IsIntegralIndex r)
    {k : ℕ} (hk : (r 1).num = (k : ℤ) + 1) (σ τ : ℂ)
    (hσ : 0 < σ.im) (hτ : 0 < τ.im) :
    sfPeriodProduct r σ / sfPeriodProduct r τ =
      Complex.exp (Real.pi * Complex.I * (τ - σ) / 12) *
        (ModularForm.eta σ / ModularForm.eta τ) *
          (qPochhammerFin (k : ℤ) τ τ / qPochhammerFin (k : ℤ) σ σ) := by
  have hsplitσ := sfPeriodProduct_split hr hk σ hσ
  have hsplitτ := sfPeriodProduct_split hr hk τ hτ
  have hQτ := qPochhammer_tau_ne_zero τ hτ
  have hFσ : qPochhammerFin (k : ℤ) σ σ ≠ 0 := by
    intro h
    rw [h] at hsplitσ
    have hQσ := qPochhammer_tau_ne_zero σ hσ
    exact hQσ (by simpa using hsplitσ.symm)
  have hFτ : qPochhammerFin (k : ℤ) τ τ ≠ 0 := by
    intro h
    rw [h] at hsplitτ
    exact hQτ (by simpa using hsplitτ.symm)
  have hPσ : sfPeriodProduct r σ = qPochhammer σ σ / qPochhammerFin (k : ℤ) σ σ := by
    apply (eq_div_iff hFσ).mpr
    simpa only [mul_comm] using hsplitσ
  have hPτ : sfPeriodProduct r τ = qPochhammer τ τ / qPochhammerFin (k : ℤ) τ τ := by
    apply (eq_div_iff hFτ).mpr
    simpa only [mul_comm] using hsplitτ
  rw [hPσ, hPτ, ← qPochhammer_self_div_eq_eta σ τ]
  field_simp [hQτ, hFσ, hFτ]
private lemma tendsto_eta_exp_correction {ι : Type*} {l : Filter ι}
    {u v : ι → ℂ} {α : ℝ} (hu : Tendsto u l (nhds (α : ℂ)))
    (hv : Tendsto v l (nhds (α : ℂ))) :
    Tendsto (fun j => Complex.exp (Real.pi * Complex.I * (u j - v j) / 12)) l
      (nhds (1 : ℂ)) := by
  have hdiff := hu.sub hv
  have hmul : Tendsto (fun j => Real.pi * Complex.I * (u j - v j) / 12) l
      (nhds (Real.pi * Complex.I * ((α : ℂ) - (α : ℂ)) / 12)) :=
    (tendsto_const_nhds.mul hdiff).div_const (12 : ℂ)
  have hexp := (Complex.continuous_exp.tendsto _).comp hmul
  simpa only [Function.comp_def, sub_self, mul_zero, zero_div, Complex.exp_zero] using hexp
private lemma tendsto_finite_eta_ratio {ι : Type*} {l : Filter ι}
    (k : ℕ) {u v : ι → ℂ} {α : ℝ} (hα : Irrational α)
    (hu : Tendsto u l (nhds (α : ℂ))) (hv : Tendsto v l (nhds (α : ℂ))) :
    Tendsto (fun j => qPochhammerFin (k : ℤ) (u j) (u j) /
      qPochhammerFin (k : ℤ) (v j) (v j)) l (nhds (1 : ℂ)) := by
  have hF : qPochhammerFin (k : ℤ) (α : ℂ) (α : ℂ) ≠ 0 := finite_eta_ne_zero k hα
  have hc := continuousAt_qPochhammerFin (k : ℤ) hF
  have hpair := hu.prodMk_nhds hu
  have hFu' := hc.tendsto.comp hpair
  have hFu : Tendsto (fun j => qPochhammerFin (k : ℤ) (u j) (u j)) l
      (nhds (qPochhammerFin (k : ℤ) (α : ℂ) (α : ℂ))) := by
    simpa only [Function.comp_def] using hFu'
  have hFv' := hc.tendsto.comp (hv.prodMk_nhds hv)
  have hFv : Tendsto (fun j => qPochhammerFin (k : ℤ) (v j) (v j)) l
      (nhds (qPochhammerFin (k : ℤ) (α : ℂ) (α : ℂ))) := by
    simpa only [Function.comp_def] using hFv'
  have hratio := hFu.div hFv hF
  change Tendsto (fun j => qPochhammerFin (k : ℤ) (u j) (u j) /
      qPochhammerFin (k : ℤ) (v j) (v j)) l
      (nhds (qPochhammerFin (k : ℤ) (α : ℂ) (α : ℂ) /
        qPochhammerFin (k : ℤ) (α : ℂ) (α : ℂ))) at hratio
  simpa only [div_self hF] using hratio
private theorem tendsto_sfPeriodProduct_div_of_eta {ι : Type*} {l : Filter ι}
    (u v : ι → ℂ) {α : ℝ} {r : Fin 2 → ℚ} (hr : IsIntegralIndex r)
    {k : ℕ} (hk : (r 1).num = (k : ℤ) + 1) (hα : Irrational α)
    (hu : Tendsto u l (nhds (α : ℂ))) (hv : Tendsto v l (nhds (α : ℂ)))
    (huim : ∀ᶠ j in l, 0 < (u j).im) (hvim : ∀ᶠ j in l, 0 < (v j).im)
    {L : ℂ} (heta : Tendsto (fun j => ModularForm.eta (v j) / ModularForm.eta (u j)) l
      (nhds L)) :
    Tendsto (fun j => sfPeriodProduct r (v j) / sfPeriodProduct r (u j)) l (nhds L) := by
  let q : ι → ℂ := fun j =>
    Complex.exp (Real.pi * Complex.I * (u j - v j) / 12) *
      (ModularForm.eta (v j) / ModularForm.eta (u j)) *
        (qPochhammerFin (k : ℤ) (u j) (u j) / qPochhammerFin (k : ℤ) (v j) (v j))
  have hlim : Tendsto q l (nhds L) := by
    have h := ((tendsto_eta_exp_correction hu hv).mul heta).mul
      (tendsto_finite_eta_ratio k hα hu hv)
    change Tendsto q l (nhds ((1 : ℂ) * L * 1)) at h
    simpa only [one_mul, mul_one] using h
  have hpoint : ∀ᶠ j in l, sfPeriodProduct r (v j) / sfPeriodProduct r (u j) = q j := by
    filter_upwards [huim, hvim] with j hju hjv
    exact sfPeriodProduct_ratio_eq_eta hr hk _ _ hjv hju
  exact hlim.congr' (hpoint.mono (fun _ h => h.symm))
theorem tendsto_sfPeriodProduct_div_integral {ι : Type*} {l : Filter ι}
    (tauSeq : ι → ℂ) {α : ℝ} {r : Fin 2 → ℚ} {M : SL(2, ℤ)} (hM : M ∈ gammaSubgroup r)
    (hr : IsIntegralIndex r) (hr1 : 0 < r 1) (hα : Irrational α)
    (hjac : 0 < fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) α) (hfix : flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) α = α)
    (htauT : Tendsto tauSeq l (nhds (α : ℂ))) (him : ∀ᶠ k in l, 0 < (tauSeq k).im) :
    Tendsto (fun k => sfPeriodProduct r (flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq k)) /
        sfPeriodProduct r (tauSeq k)) l (nhds (sfModularCocycleRealTotal r M hM α)) := by
  let k : ℕ := ((r 1).num - 1).toNat
  have hnum : 0 < (r 1).num := Rat.num_pos.mpr hr1
  have hk : (r 1).num = (k : ℤ) + 1 := by
    dsimp [k]
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ (r 1).num - 1)]
    omega
  have hdenC : fltDenominator (M : (Matrix (Fin 2) (Fin 2) ℤ)) (α : ℂ) ≠ 0 := by
    rw [← ofReal_fltDenominator]
    exact_mod_cast hjac.ne'
  have htauT' : Tendsto (fun j => flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq j)) l
      (nhds (α : ℂ)) := by
    convert flt_tendsto (M : (Matrix (Fin 2) (Fin 2) ℤ)) htauT hdenC using 1
    rw [← ofReal_flt, hfix]
  have him' : ∀ᶠ j in l, 0 < (flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq j)).im := by
    filter_upwards [him] with j hj
    exact flt_im_pos M hj
  have heta := tendsto_eta_flt_div_eta tauSeq hα hjac hfix htauT him
  have hlim := tendsto_sfPeriodProduct_div_of_eta tauSeq
    (fun j => flt (M : (Matrix (Fin 2) (Fin 2) ℤ)) (tauSeq j)) hr hk hα htauT htauT' him him' heta
  rw [sfModularCocycleRealTotal_integral_of_flt_eq_self hα hr hM hjac hfix,
    ite_eq_left hr1]
  simpa only [etaMultiplier] using hlim
end SIC
end
end

section
noncomputable section
open scoped MatrixGroups
namespace SIC
private lemma zeroClass_integral : IsIntegralIndex ![(0 : ℚ), 1] := by
  intro i
  fin_cases i
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
private abbrev zeroClassIndex (a d : ℕ) (b : ℤ) (p : Fin d × Fin a) : Fin 2 → ℚ :=
  sfUpperTriangularIndex ![(0 : ℚ), 1] a d b p.2 p.1
private abbrev zeroClassFactors (a d : ℕ) (b : ℤ) : Finset (Fin 2 → ℚ) := by
  classical
  exact (Finset.univ.image (zeroClassIndex a d b)).filter (fun s => ¬ IsIntegralIndex s)
private theorem unique_integral_upperTriangularIndex {a d : ℕ} (ha : 0 < a) (hd : 0 < d)
    (b : ℤ) : ∃! p : Fin d × Fin a,
      IsIntegralIndex (sfUpperTriangularIndex ![(0 : ℚ), 1] a d b p.2 p.1) := by
  classical
  let r : Fin 2 → ℚ := ![0, 1]
  let U : (Matrix (Fin 2) (Fin 2) ℤ) := !![(a : ℤ), b; 0, (d : ℤ)]
  let index : Fin d × Fin a → Fin 2 → ℚ := fun p =>
    sfUpperTriangularIndex r a d b p.2 p.1
  have hT : IsPreimageTransversal U r (Finset.univ.image index) :=
    isPreimageTransversal_upperTriangular r ha hd b
  have hr : IsIntegralIndex r := zeroClass_integral
  have hzero : IsIntegralIndex (ratVecAction U (0 : Fin 2 → ℚ) - r) := by
    simpa [ratVecAction] using (isIntegralIndex_neg_iff r).mpr hr
  obtain ⟨s, hs, hsub⟩ := hT.exists_mem 0 hzero
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hs
  have hp : IsIntegralIndex (index p) :=
    (isIntegralIndex_neg_iff (index p)).mp (by simpa using hsub)
  refine ⟨p, hp, ?_⟩
  intro q hq
  have hval : index p = index q :=
    hT.eq_of_isIntegralIndex_sub _ (Finset.mem_image_of_mem _ (Finset.mem_univ p))
      _ (Finset.mem_image_of_mem _ (Finset.mem_univ q)) (isIntegralIndex_sub hp hq)
  exact (sfUpperTriangularIndex_injective r a d b) hval.symm
private theorem upperTriangularIndex_zero_second_pos {a d : ℕ} (hd : 0 < d) (b : ℤ)
    (p : Fin d × Fin a) :
    0 < sfUpperTriangularIndex ![(0 : ℚ), 1] a d b p.2 p.1 1 := by
  simp only [sfUpperTriangularIndex, Matrix.cons_val_one, Matrix.cons_val_zero]
  exact div_pos (by positivity) (by exact_mod_cast hd)
open Classical in
private theorem upperTriangular_zero_product_split {a d : ℕ} (b : ℤ)
    (q : (Fin 2 → ℚ) → ℂ) (p₀ : Fin d × Fin a)
    (hp₀ : IsIntegralIndex (sfUpperTriangularIndex ![(0 : ℚ), 1] a d b p₀.2 p₀.1))
    (hp₀_unique : ∀ p : Fin d × Fin a,
      IsIntegralIndex (sfUpperTriangularIndex ![(0 : ℚ), 1] a d b p.2 p.1) → p = p₀) :
    (∏ p : Fin d × Fin a,
      q (sfUpperTriangularIndex ![(0 : ℚ), 1] a d b p.2 p.1)) =
      q (sfUpperTriangularIndex ![(0 : ℚ), 1] a d b p₀.2 p₀.1) *
        ∏ s ∈ (Finset.univ.image fun p : Fin d × Fin a =>
          sfUpperTriangularIndex ![(0 : ℚ), 1] a d b p.2 p.1).filter
            (fun s => ¬ IsIntegralIndex s), q s := by
  classical
  let index : Fin d × Fin a → Fin 2 → ℚ := fun p =>
    sfUpperTriangularIndex ![(0 : ℚ), 1] a d b p.2 p.1
  let T : Finset (Fin 2 → ℚ) := Finset.univ.image index
  have hfilter : T.filter IsIntegralIndex = {index p₀} := by
    ext s
    constructor
    · intro hs
      obtain ⟨hsT, hsi⟩ := Finset.mem_filter.mp hs
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hsT
      exact Finset.mem_singleton.mpr (congrArg index (hp₀_unique p hsi))
    · intro hs
      rw [Finset.mem_singleton] at hs
      subst s
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ p₀), hp₀⟩
  change (∏ p : Fin d × Fin a, q (index p)) =
    q (index p₀) * ∏ s ∈ T.filter (fun s => ¬ IsIntegralIndex s), q s
  rw [← Finset.prod_image
    (sfUpperTriangularIndex_injective ![(0 : ℚ), 1] a d b).injOn,
    ← Finset.prod_filter_mul_prod_filter_not T IsIntegralIndex q, hfilter]
  simp only [Finset.prod_singleton]
open Classical in
private theorem upperTriangular_zero_ratio_split {a d : ℕ} (ha : 0 < a) (hd : 0 < d)
    (b : ℤ) {C D : SL(2, ℤ)}
    (hconj : !![(a : ℤ), b; 0, (d : ℤ)] * (C : (Matrix (Fin 2) (Fin 2) ℤ)) =
      (D : (Matrix (Fin 2) (Fin 2) ℤ)) * !![(a : ℤ), b; 0, (d : ℤ)])
    (p₀ : Fin d × Fin a)
    (hp₀ : IsIntegralIndex (zeroClassIndex a d b p₀))
    (hp₀_unique : ∀ p : Fin d × Fin a,
      IsIntegralIndex (zeroClassIndex a d b p) → p = p₀)
    {τ : ℂ} (hτ : 0 < τ.im) :
    sfPeriodProduct ![(0 : ℚ), 1]
        (flt (D : (Matrix (Fin 2) (Fin 2) ℤ)) (((a : ℂ) * τ + (b : ℂ)) / (d : ℂ))) /
      sfPeriodProduct ![(0 : ℚ), 1] (((a : ℂ) * τ + (b : ℂ)) / (d : ℂ)) =
      (sfPeriodProduct (zeroClassIndex a d b p₀)
        (flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) τ) /
        sfPeriodProduct (zeroClassIndex a d b p₀) τ) *
      ∏ s ∈ zeroClassFactors a d b,
        sfPeriodProduct s (flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) τ) / sfPeriodProduct s τ := by
  classical
  let r : Fin 2 → ℚ := ![0, 1]
  let index : Fin d × Fin a → Fin 2 → ℚ := fun p =>
    sfUpperTriangularIndex r a d b p.2 p.1
  let q (s : Fin 2 → ℚ) : ℂ :=
    sfPeriodProduct s (flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) τ) / sfPeriodProduct s τ
  rw [flt_upperTriangular_semiconj_complex a d hd b C D hconj τ hτ]
  rw [sfPeriodProduct_ratio_upperTriangular r a d ha hd b C τ hτ]
  change (∏ ell : Fin d, ∏ j : Fin a, q (index (ell, j))) = _
  rw [← Fintype.prod_prod_type (fun p : Fin d × Fin a => q (index p))]
  simpa only [zeroClassIndex, zeroClassFactors, q, index] using
    upperTriangular_zero_product_split b q p₀ hp₀ hp₀_unique
open Classical in
private theorem upperTriangular_zero_orbits_total {a d : ℕ} (ha : 0 < a) (hd : 0 < d)
    (b : ℤ) {C D : SL(2, ℤ)}
    (hconj : !![(a : ℤ), b; 0, (d : ℤ)] * (C : (Matrix (Fin 2) (Fin 2) ℤ)) =
      (D : (Matrix (Fin 2) (Fin 2) ℤ)) * !![(a : ℤ), b; 0, (d : ℤ)])
    {α : ℝ} (hα : Irrational α) (hfix : flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) α = α)
    (hj : 0 < fltDenominator (C : (Matrix (Fin 2) (Fin 2) ℤ)) α)
    (p₀ : Fin d × Fin a)
    (hp₀ : IsIntegralIndex (zeroClassIndex a d b p₀))
    (hp₀_unique : ∀ p : Fin d × Fin a,
      IsIntegralIndex (zeroClassIndex a d b p) → p = p₀)
    {R : Finset (Fin 2 → ℚ)} {m : (Fin 2 → ℚ) → ℕ+}
    (hR : IsOrbitDecomposition C
      (zeroClassFactors a d b) R m)
    (hβ : Irrational (((a : ℝ) * α + b) / d))
    (hfixD : flt (D : (Matrix (Fin 2) (Fin 2) ℤ)) (((a : ℝ) * α + b) / d) =
      ((a : ℝ) * α + b) / d)
    (hjD : 0 < fltDenominator (D : (Matrix (Fin 2) (Fin 2) ℤ)) (((a : ℝ) * α + b) / d)) :
    sfModularCocycleRealTotal ![(0 : ℚ), 1] D
      (mem_gammaSubgroup_of_integral zeroClass_integral D) (((a : ℝ) * α + b) / d) =
      sfModularCocycleRealTotal
        (zeroClassIndex a d b p₀) C
        (mem_gammaSubgroup_of_integral hp₀ C) α *
        ∏ y ∈ R, sfModularCocycleReal' y (C ^ (m y : ℕ)) α := by
  classical
  let r : Fin 2 → ℚ := ![0, 1]
  let index : Fin d × Fin a → Fin 2 → ℚ := fun p =>
    sfUpperTriangularIndex r a d b p.2 p.1
  let T : Finset (Fin 2 → ℚ) := Finset.univ.image index
  have hD : D ∈ gammaSubgroup r := mem_gammaSubgroup_of_integral zeroClass_integral D
  have hC₀ : C ∈ gammaSubgroup (index p₀) := mem_gammaSubgroup_of_integral hp₀ C
  have hleft := tendsto_sfPeriodProduct_div_integral
    (fun n ↦ ((a : ℂ) * sfUpperApproach α n + (b : ℂ)) / (d : ℂ)) hD
    zeroClass_integral (by simp [r]) hβ hjD hfixD
    (tendsto_sfUpperTriangularApproach a d b α)
    (Filter.Eventually.of_forall (sfUpperTriangularApproach_im_pos a d ha hd b α))
  have hint := tendsto_sfPeriodProduct_div_integral
    (sfUpperApproach α) hC₀ hp₀
    (upperTriangularIndex_zero_second_pos hd b p₀) hα hj hfix
    (tendsto_sfUpperApproach α)
    (Filter.Eventually.of_forall (sfUpperApproach_im_pos α))
  have hnonint : ∀ s ∈ T.filter (fun s => ¬ IsIntegralIndex s), ¬ IsIntegralIndex s := by
    intro s hs
    exact (Finset.mem_filter.mp hs).2
  have hdistinct : ∀ s ∈ T.filter (fun s => ¬ IsIntegralIndex s),
      ∀ s' ∈ T.filter (fun s => ¬ IsIntegralIndex s),
        IsIntegralIndex (s - s') → s = s' := by
    intro s hs s' hs' hsub
    have hT : IsPreimageTransversal !![(a : ℤ), b; 0, (d : ℤ)] r T :=
      isPreimageTransversal_upperTriangular r ha hd b
    exact hT.eq_of_isIntegralIndex_sub s (Finset.mem_filter.mp hs).1
      s' (Finset.mem_filter.mp hs').1 hsub
  have hR' : IsOrbitDecomposition C (T.filter (fun s => ¬ IsIntegralIndex s)) R m := by
    simpa only [zeroClassFactors, zeroClassIndex, T, index, r] using hR
  have horbit := tendsto_prod_sfPeriodProduct_div_orbits (sfUpperApproach α)
    hα hfix hj hnonint hdistinct hR' (tendsto_sfUpperApproach α)
    (Filter.Eventually.of_forall (sfUpperApproach_im_pos α))
  apply tendsto_nhds_unique hleft
  apply (hint.mul horbit).congr'
  filter_upwards with n
  exact (upperTriangular_zero_ratio_split ha hd b hconj p₀ hp₀ hp₀_unique
    (sfUpperApproach_im_pos α n)).symm
private theorem integral_total_pos_second {s : Fin 2 → ℚ} {C : SL(2, ℤ)} {α : ℝ}
    (hs : IsIntegralIndex s) (hs1 : 0 < s 1) (hα : Irrational α)
    (hfix : flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) α = α)
    (hj : 0 < fltDenominator (C : (Matrix (Fin 2) (Fin 2) ℤ)) α) :
    sfModularCocycleRealTotal s C (mem_gammaSubgroup_of_integral hs C) α =
      etaMultiplier C * (Real.sqrt (fltDenominator (C : (Matrix (Fin 2) (Fin 2) ℤ)) α) : ℂ) := by
  rw [sfModularCocycleRealTotal_integral_of_flt_eq_self hα hs
    (mem_gammaSubgroup_of_integral hs C) hj hfix, ite_eq_left hs1]
  rfl
open Classical in
private theorem prod_zero_upperTriangular_orbits {a d : ℕ} (ha : 0 < a) (hd : 0 < d) (b : ℤ)
    {C D : SL(2, ℤ)}
    (hconj : !![(a : ℤ), b; 0, (d : ℤ)] * (C : (Matrix (Fin 2) (Fin 2) ℤ)) =
      (D : (Matrix (Fin 2) (Fin 2) ℤ)) * !![(a : ℤ), b; 0, (d : ℤ)])
    {α : ℝ} (hα : Irrational α) (hfix : flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) α = α)
    (hj : 0 < fltDenominator (C : (Matrix (Fin 2) (Fin 2) ℤ)) α)
    {R : Finset (Fin 2 → ℚ)} {m : (Fin 2 → ℚ) → ℕ+}
    (hR : IsOrbitDecomposition C
      ((Finset.univ.image fun p : Fin d × Fin a =>
        sfUpperTriangularIndex ![(0 : ℚ), 1] a d b p.2 p.1).filter
        fun s => ¬ IsIntegralIndex s) R m) :
    ∏ y ∈ R, sfModularCocycleReal' y (C ^ (m y : ℕ)) α =
      etaMultiplier D / etaMultiplier C := by
  classical
  let r : Fin 2 → ℚ := ![0, 1]
  let index : Fin d × Fin a → Fin 2 → ℚ := fun p =>
    sfUpperTriangularIndex r a d b p.2 p.1
  let β : ℝ := ((a : ℝ) * α + b) / d
  let J : ℂ := ((Real.sqrt (fltDenominator (C : (Matrix (Fin 2) (Fin 2) ℤ)) α) : ℝ) : ℂ)
  obtain ⟨p₀, hp₀, hp₀_unique⟩ := unique_integral_upperTriangularIndex ha hd b
  have hdZ : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have hβ : Irrational β := ((hα.natCast_mul ha.ne').add_intCast b).div_natCast hd.ne'
  have hjD : 0 < fltDenominator (D : (Matrix (Fin 2) (Fin 2) ℤ)) β := by
    rw [show fltDenominator (D : (Matrix (Fin 2) (Fin 2) ℤ)) β =
      fltDenominator (C : (Matrix (Fin 2) (Fin 2) ℤ)) α from by
        simpa only [β, Int.cast_natCast] using
          fltDenominator_eq_of_upperTriangular_semiconj hdZ hconj α]
    exact hj
  have hfixD : flt (D : (Matrix (Fin 2) (Fin 2) ℤ)) β = β :=
    flt_upperTriangular_eq_self_of_semiconj hdZ hconj hj.ne' hfix
  have hD : D ∈ gammaSubgroup r := mem_gammaSubgroup_of_integral zeroClass_integral D
  have hC₀ : C ∈ gammaSubgroup (index p₀) := mem_gammaSubgroup_of_integral hp₀ C
  have htotal : sfModularCocycleRealTotal r D hD β =
      sfModularCocycleRealTotal (index p₀) C hC₀ α *
        ∏ y ∈ R, sfModularCocycleReal' y (C ^ (m y : ℕ)) α :=
    upperTriangular_zero_orbits_total ha hd b hconj hα hfix hj p₀ hp₀ hp₀_unique
      (by simpa only [zeroClassFactors, zeroClassIndex] using hR) hβ hfixD hjD
  have hJ : J ≠ 0 := by
    change (((Real.sqrt (fltDenominator (C : (Matrix (Fin 2) (Fin 2) ℤ)) α) : ℝ) : ℂ) ≠ 0)
    exact_mod_cast (Real.sqrt_pos.mpr hj).ne'
  have hleftVal : sfModularCocycleRealTotal r D hD β = etaMultiplier D * J := by
    rw [integral_total_pos_second zeroClass_integral (by simp) hβ hfixD hjD]
    rw [show fltDenominator (D : (Matrix (Fin 2) (Fin 2) ℤ)) β =
      fltDenominator (C : (Matrix (Fin 2) (Fin 2) ℤ)) α from by
        simpa only [β, Int.cast_natCast] using
          fltDenominator_eq_of_upperTriangular_semiconj hdZ hconj α]
  have hintVal : sfModularCocycleRealTotal (index p₀) C hC₀ α =
      etaMultiplier C * J :=
    integral_total_pos_second hp₀ (upperTriangularIndex_zero_second_pos hd b p₀)
      hα hfix hj
  have hcancel : etaMultiplier D = etaMultiplier C *
      (∏ y ∈ R, sfModularCocycleReal' y (C ^ (m y : ℕ)) α) := by
    apply mul_right_cancel₀ hJ
    calc
      etaMultiplier D * J = _ := hleftVal.symm.trans htotal
      _ = (etaMultiplier C * _) * J := by rw [hintVal]; ring
  apply (eq_div_iff (etaMultiplier_ne_zero C)).2
  calc
    (∏ y ∈ R, sfModularCocycleReal' y (C ^ (m y : ℕ)) α) * etaMultiplier C =
        etaMultiplier C * _ := mul_comm _ _
    _ = etaMultiplier D := hcancel.symm
open scoped Classical in
theorem prod_sfModularCocycleReal'_orbits_preimage_zero {f : ℕ} (hf : 0 < f) {B : (Matrix (Fin 2) (Fin 2) ℤ)}
    (hB : B ∈ Gf (f : ℤ)) {A C : SL(2, ℤ)}
    (hconj : B * (C : (Matrix (Fin 2) (Fin 2) ℤ)) = (A : (Matrix (Fin 2) (Fin 2) ℤ)) * B)
    {α : ℝ} (hα : Irrational α) (hfix : flt (C : (Matrix (Fin 2) (Fin 2) ℤ)) α = α)
    (hjC : 0 < fltDenominator (C : (Matrix (Fin 2) (Fin 2) ℤ)) α) (hjB : 0 < fltDenominator B α)
    {S R : Finset (Fin 2 → ℚ)} {m : (Fin 2 → ℚ) → ℕ+} (hS : IsPreimageTransversal B 0 S)
    (hR : IsOrbitDecomposition C (S.filter fun s => ¬ IsIntegralIndex s) R m) :
    ∏ y ∈ R, sfModularCocycleReal' y (C ^ (m y : ℕ)) α =
      etaMultiplier A / etaMultiplier C := by
  classical
  obtain ⟨a, d, b, Q, had, _, _, hfac⟩ :=
    exists_eq_upperTriangular_mul_of_mem_Gf hf hB
  have hadpos : 0 < a * d := by simpa only [had] using hf
  have ha : 0 < a := Nat.pos_of_mul_pos_right hadpos
  have hd : 0 < d := Nat.pos_of_mul_pos_left hadpos
  let r : Fin 2 → ℚ := ![0, 1]
  let U : (Matrix (Fin 2) (Fin 2) ℤ) := !![(a : ℤ), b; 0, (d : ℤ)]
  let C' : SL(2, ℤ) := Q * C * Q⁻¹
  let α' : ℝ := flt (Q : (Matrix (Fin 2) (Fin 2) ℤ)) α
  let index : Fin d × Fin a → Fin 2 → ℚ := fun p =>
    sfUpperTriangularIndex r a d b p.2 p.1
  let action : (Fin 2 → ℚ) → Fin 2 → ℚ := ratVecAction (Q : (Matrix (Fin 2) (Fin 2) ℤ))
  let invAction : (Fin 2 → ℚ) → Fin 2 → ℚ :=
    ratVecAction ((Q⁻¹ : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ))
  let T := Finset.univ.image index
  let S₀ := T.image invAction
  let m' : (Fin 2 → ℚ) → ℕ+ := fun t => m (invAction t)
  have hQden := fltDenominator_ne_zero_of_irrational hα Q
  have hjQ : 0 < fltDenominator (Q : (Matrix (Fin 2) (Fin 2) ℤ)) α :=
    fltDenominator_pos_of_upperTriangular_factor a d b Q hd hfac hQden hjB
  have hα' : Irrational α' := Irrational.flt hα Q
  have hfix' : flt (C' : (Matrix (Fin 2) (Fin 2) ℤ)) α' = α' :=
    flt_mul_mul_inv_of_flt_eq_self Q hQden hjC.ne' hfix
  have hjC' : 0 < fltDenominator (C' : (Matrix (Fin 2) (Fin 2) ℤ)) α' := by
    rw [fltDenominator_mul_mul_inv_of_flt_eq_self Q hQden hjC.ne' hfix]
    exact hjC
  have hconj' : U * (C' : (Matrix (Fin 2) (Fin 2) ℤ)) = (A : (Matrix (Fin 2) (Fin 2) ℤ)) * U :=
    upperTriangular_semiconj_of_factor a d b Q hfac hconj
  have hT : IsPreimageTransversal U r T :=
    isPreimageTransversal_upperTriangular r ha hd b
  have hT0 : IsPreimageTransversal U 0 T :=
    hT.of_isIntegralIndex_sub (by simpa only [sub_zero] using zeroClass_integral)
  have hS₀ : IsPreimageTransversal B 0 S₀ := by
    rw [hfac]
    exact hT0.image_ratVecAction_inv Q
  have himage : S₀.image action = T := by
    simp only [S₀, T, Finset.image_image, Function.comp_def, action, invAction,
      ratVecAction_ratVecAction_inv]
  have hR₀ : IsOrbitDecomposition C (S₀.filter fun s => ¬ IsIntegralIndex s) R m := by
    obtain ⟨hTS, hST⟩ := hS.congruent_nonintegral hS₀
    exact hR.of_congruent_set hTS hST
  have hfilterimage :
      (S₀.filter fun s => ¬ IsIntegralIndex s).image action =
        T.filter (fun s => ¬ IsIntegralIndex s) := by
    simpa only [action, himage] using nonintegral_image_ratVecAction S₀ Q
  have hR' : IsOrbitDecomposition C' (T.filter fun s => ¬ IsIntegralIndex s)
      (R.image action) m' := by
    simpa only [C', action, invAction, m', hfilterimage] using
      hR₀.image_ratVecAction Q
  have hupper := prod_zero_upperTriangular_orbits ha hd b hconj' hα' hfix' hjC' hR'
  have hactinj : Function.Injective action := by
    intro s t hst
    have h := congrArg invAction hst
    simpa only [action, invAction, ratVecAction_inv_ratVecAction] using h
  have hpoint (y : Fin 2 → ℚ) (hy : y ∈ R) :
      sfModularCocycleReal' (action y) (C' ^ (m' (action y) : ℕ)) α' =
        sfModularCocycleReal' y (C ^ (m y : ℕ)) α := by
    have hmem : C ^ (m y : ℕ) ∈ gammaSubgroup y :=
      mem_gammaSubgroup_of_isIntegralIndex (hR.period y hy)
    have hnon : ¬ IsIntegralIndex y :=
      hR.not_isIntegralIndex_of_mem (fun s hs => (Finset.mem_filter.mp hs).2) hy
    simpa only [action, C', α', m', invAction, ratVecAction_inv_ratVecAction] using
      sfModularCocycleReal'_conj_pow (m y : ℕ) hmem Q hα hnon hfix hjC hjQ
  calc
    (∏ y ∈ R, sfModularCocycleReal' y (C ^ (m y : ℕ)) α) =
        ∏ t ∈ R.image action, sfModularCocycleReal' t (C' ^ (m' t : ℕ)) α' := by
          rw [Finset.prod_image hactinj.injOn]
          exact Finset.prod_congr rfl (fun y hy => (hpoint y hy).symm)
    _ = etaMultiplier A / etaMultiplier C' := hupper
    _ = etaMultiplier A / etaMultiplier C := by rw [etaMultiplier_conj Q C]
end SIC
end
end

section
noncomputable section
open scoped MatrixGroups
namespace SIC
variable {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
variable {F : RealQuadraticFieldData K}
private theorem characteristic_preimageTransversal {B B' : PseudolatticeBasis F}
    {M : (Matrix (Fin 2) (Fin 2) ℤ)} (hdet : 0 < M.det)
    (hM : IsPairMap M B.tau ((M.det : K) * B'.scale / B.scale) B'.tau)
    {T : Finset K} (hT : IsQuotientTransversal B.submodule B'.submodule T) (x : K) :
    IsPreimageTransversal M (B'.characteristic x)
      (T.image fun t => B.characteristic (x + t)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    rw [← B.characteristic_eq_ratVecAction_of_inclusion hdet hM,
      ← B'.characteristic_sub]
    exact (B'.isIntegralIndex_characteristic_iff _).mpr (by
      simpa only [add_sub_cancel_left] using hT.mem t ht)
  · intro s hs s' hs' hss'
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨t', ht', rfl⟩ := Finset.mem_image.mp hs'
    rw [← B.characteristic_sub] at hss'
    have hsub : t - t' ∈ B.submodule := by
      convert (B.isIntegralIndex_characteristic_iff _).mp hss' using 1; ring
    rw [hT.eq_of_sub_mem t ht t' ht' hsub]
  · intro s hs
    let y : K := B.scale * fracSymplecticFormRat s B.tau
    have hy : B.characteristic y = s := B.characteristic_scale_fracSymplecticFormRat s
    have hyx : y - x ∈ B'.submodule := by
      apply (B'.isIntegralIndex_characteristic_iff _).mp
      rw [B'.characteristic_sub,
        B.characteristic_eq_ratVecAction_of_inclusion hdet hM, hy]
      exact hs
    obtain ⟨t, ht, hyt⟩ := hT.exists_mem (y - x) hyx
    refine ⟨B.characteristic (x + t), Finset.mem_image.mpr ⟨t, ht, rfl⟩, ?_⟩
    rw [← hy, ← B.characteristic_sub]
    apply (B.isIntegralIndex_characteristic_iff _).mpr
    convert hyt using 1; ring
private def orbitReverse (n j : ℕ) : ℕ := if j = 0 then 0 else n - j
private theorem orbitReverse_lt {n j : ℕ} (hn : 0 < n) (hj : j < n) :
    orbitReverse n j < n := by
  unfold orbitReverse
  split_ifs with hzero
  · omega
  · omega
private theorem orbitReverse_involutive {n j : ℕ} (hn : 0 < n) (hj : j < n) :
    orbitReverse n (orbitReverse n j) = j := by
  unfold orbitReverse
  split_ifs with hzero hzero'
  · omega
  · omega
  · omega
  · omega
private theorem period_inv_pow_mem {B : PseudolatticeBasis F} {ε : K}
    (h : B.IsPeriod ε) {z : K} (hz : z ∈ B.submodule) (j : ℕ) :
    (ε⁻¹) ^ j * z ∈ B.submodule := by
  induction j with
  | zero => simpa using hz
  | succ j ih => simpa only [pow_succ', mul_assoc] using h.inv_mul_mem ih
private theorem orbit_reverse_congruent {B : PseudolatticeBasis F} {ε y : K}
    (h : B.IsPeriod ε) {n j : ℕ} (hj : j < n)
    (hper : ε ^ n * y - y ∈ B.submodule) :
    ε ^ j * y - (ε⁻¹) ^ (orbitReverse n j) * y ∈ B.submodule := by
  by_cases hzero : j = 0
  · simp [orbitReverse, hzero]
  · have hle : j ≤ n := hj.le
    have heq : n = j + (n - j) := by omega
    have hmem := period_inv_pow_mem h hper (n - j)
    have hcancel : (ε⁻¹) ^ (n - j) * ε ^ (n - j) = 1 := by
      rw [inv_pow]
      exact inv_mul_cancel₀ (pow_ne_zero _ h.ne_zero)
    have halg : (ε⁻¹) ^ (n - j) * (ε ^ n * y - y) =
        ε ^ j * y - (ε⁻¹) ^ (n - j) * y := by
      have hp : ε ^ n = ε ^ j * ε ^ (n - j) := by
        conv_lhs => rw [heq, pow_add]
      rw [hp]
      calc
        _ = ((ε⁻¹) ^ (n - j) * ε ^ (n - j)) * ε ^ j * y -
            (ε⁻¹) ^ (n - j) * y := by ring
        _ = _ := by rw [hcancel, one_mul]
    have hrev : orbitReverse n j = n - j := by simp [orbitReverse, hzero]
    rw [hrev, ← halg]
    exact hmem
private theorem characteristic_inv_pow {B : PseudolatticeBasis F} {ε : K}
    (h : B.IsPeriod ε) (y : K) (j : ℕ) :
    B.characteristic ((ε⁻¹) ^ j * y) =
      ratVecAction ((h.matrix ^ j : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) (B.characteristic y) := by
  induction j with
  | zero => simp [ratVecAction_one]
  | succ j ih =>
      rw [pow_succ', mul_assoc, h.characteristic_inv_mul, ih, pow_succ',
        Matrix.SpecialLinearGroup.coe_mul, ratVecAction_mul]
private theorem characteristic_injective (B : PseudolatticeBasis F) :
    Function.Injective B.characteristic := by
  intro y z hyz
  have h := congrArg (fun s => B.scale * fracSymplecticFormRat s B.tau) hyz
  simpa [B.fracSymplecticFormRat_characteristic, B.scale_ne_zero] using h
private theorem orbit_pow_sub_mem {B' : PseudolatticeBasis F} {ε x y : K}
    (h' : B'.IsPeriod ε) (hx : (ε - 1) * x ∈ B'.submodule)
    (hy : y - x ∈ B'.submodule) (j : ℕ) :
    ε ^ j * y - x ∈ B'.submodule := by
  induction j with
  | zero => simpa using hy
  | succ j ih =>
      have hsum := B'.submodule.add_mem (h'.mul_mem ih) hx
      convert hsum using 1
      rw [pow_succ']
      ring
private theorem orbit_inverse_period {B : PseudolatticeBasis F} {ε y : K}
    (h : B.IsPeriod ε) {n : ℕ} (hper : ε ^ n * y - y ∈ B.submodule) :
    (ε⁻¹) ^ n * y - y ∈ B.submodule := by
  have hmem := period_inv_pow_mem h hper n
  have hcancel : (ε⁻¹) ^ n * ε ^ n = 1 := by
    rw [inv_pow]
    exact inv_mul_cancel₀ (pow_ne_zero _ h.ne_zero)
  have heq : (ε⁻¹) ^ n * (ε ^ n * y - y) = y - (ε⁻¹) ^ n * y := by
    rw [mul_sub, ← mul_assoc, hcancel, one_mul]
  have := B.submodule.neg_mem hmem
  simpa only [heq, neg_sub] using this
private theorem orbit_forward_reverse {B B' : PseudolatticeBasis F} {ε x y : K}
    (h : B.IsPeriod ε) {Y : Finset K} {m : K → ℕ+}
    (hY : IsOrbitTransversal B.submodule B'.submodule ε x Y m)
    (hy : y ∈ Y) {j : ℕ} (hj : j < (m y : ℕ)) :
    ε ^ (orbitReverse (m y : ℕ) j) * y - (ε⁻¹) ^ j * y ∈ B.submodule := by
  have hk := orbitReverse_lt (m y).pos hj
  have h := orbit_reverse_congruent h hk (hY.period y hy)
  simpa only [orbitReverse_involutive (m y).pos hj] using h
private theorem characteristic_orbit_injective {B B' : PseudolatticeBasis F} {ε x : K}
    (h : B.IsPeriod ε) {Y : Finset K} {m : K → ℕ+}
    (hY : IsOrbitTransversal B.submodule B'.submodule ε x Y m)
    {y y' : K} (hy : y ∈ Y) (hy' : y' ∈ Y) {j j' : ℕ}
    (hj : j < (m y : ℕ)) (hj' : j' < (m y' : ℕ))
    (hdiff : IsIntegralIndex
      (ratVecAction ((h.matrix ^ j : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) (B.characteristic y) -
        ratVecAction ((h.matrix ^ j' : SL(2, ℤ)) : (Matrix (Fin 2) (Fin 2) ℤ)) (B.characteristic y'))) :
    B.characteristic y = B.characteristic y' ∧ j = j' := by
  rw [← characteristic_inv_pow h, ← characteristic_inv_pow h,
    ← B.characteristic_sub] at hdiff
  have hdiffI := (B.isIntegralIndex_characteristic_iff _).mp hdiff
  let k := orbitReverse (m y : ℕ) j
  let k' := orbitReverse (m y' : ℕ) j'
  have hk : k < (m y : ℕ) := orbitReverse_lt (m y).pos hj
  have hk' : k' < (m y' : ℕ) := orbitReverse_lt (m y').pos hj'
  have hforward : ε ^ k * y - ε ^ k' * y' ∈ B.submodule := by
    have hh := B.submodule.sub_mem
      (orbit_forward_reverse h hY hy hj) (orbit_forward_reverse h hY hy' hj')
    convert B.submodule.add_mem hh hdiffI using 1
    ring
  obtain ⟨hyy', hkk'⟩ := hY.pow_injective y hy y' hy' k hk k' hk' hforward
  constructor
  · exact congrArg B.characteristic hyy'
  · subst y'
    have hjj' : j = j' := by
      calc
        j = orbitReverse (m y : ℕ) k := (orbitReverse_involutive (m y).pos hj).symm
        _ = orbitReverse (m y : ℕ) k' := by rw [hkk']
        _ = j' := orbitReverse_involutive (m y).pos hj'
    exact hjj'
private theorem orbit_characteristic_decomposition {B B' : PseudolatticeBasis F} {ε x : K}
    (h : B.IsPeriod ε) (h' : B'.IsPeriod ε) (hle : B.submodule ≤ B'.submodule)
    (hx : (ε - 1) * x ∈ B'.submodule) {Y : Finset K} {m : K → ℕ+}
    (hY : IsOrbitTransversal B.submodule B'.submodule ε x Y m)
    {T : Finset K} (hT : IsQuotientTransversal B.submodule B'.submodule T) :
    IsOrbitDecomposition h.matrix
      (T.image fun t => B.characteristic (x + t)) (Y.image B.characteristic)
      (fun s => m (B.scale * fracSymplecticFormRat s B.tau)) := by
  classical
  have hlift (y : K) : B.scale * fracSymplecticFormRat (B.characteristic y) B.tau = y := by
    rw [B.fracSymplecticFormRat_characteristic]
    exact mul_div_cancel₀ y B.scale_ne_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hr
    rw [hlift, ← characteristic_inv_pow h, ← B.characteristic_sub]
    exact (B.isIntegralIndex_characteristic_iff _).mpr
      (orbit_inverse_period h (hY.period y hy))
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨y, hy, j, hj, hcong⟩ := hY.exists_pow (x + t) (by
      simpa only [add_sub_cancel_left] using hT.mem t ht)
    let k := orbitReverse (m y : ℕ) j
    refine ⟨B.characteristic y, Finset.mem_image.mpr ⟨y, hy, rfl⟩,
      k, by simpa only [hlift] using orbitReverse_lt (m y).pos hj, ?_⟩
    rw [← characteristic_inv_pow h, ← B.characteristic_sub]
    apply (B.isIntegralIndex_characteristic_iff _).mpr
    have hcong' := orbit_reverse_congruent h hj (hY.period y hy)
    convert B.submodule.add_mem hcong hcong' using 1
    ring
  · intro r hr j hj
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hr
    rw [hlift] at hj
    let k := orbitReverse (m y : ℕ) j
    have hk : k < (m y : ℕ) := orbitReverse_lt (m y).pos hj
    have hcong : ε ^ k * y - (ε⁻¹) ^ j * y ∈ B.submodule := orbit_forward_reverse h hY hy hj
    have hzJ : (ε⁻¹) ^ j * y - x ∈ B'.submodule := by
      have hpow := orbit_pow_sub_mem h' hx (hY.sub_mem y hy) k
      convert B'.submodule.sub_mem hpow (hle hcong) using 1
      ring
    obtain ⟨t, ht, hzt⟩ := hT.exists_mem ((ε⁻¹) ^ j * y - x) hzJ
    refine ⟨B.characteristic (x + t), Finset.mem_image.mpr ⟨t, ht, rfl⟩, ?_⟩
    rw [← characteristic_inv_pow h, ← B.characteristic_sub]
    apply (B.isIntegralIndex_characteristic_iff _).mpr
    convert B.submodule.neg_mem hzt using 1
    ring
  · intro r hr r' hr' j hj j' hj' hdiff
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hr'
    rw [hlift] at hj hj'
    exact characteristic_orbit_injective h hY hy hy' hj hj' hdiff
open scoped Classical in
private theorem IsOrbitTransversal.zero_orbit {B B' : PseudolatticeBasis F} {ε x : K}
    (h : B.IsPeriod ε) {Y : Finset K} {m : K → ℕ+}
    (hY : IsOrbitTransversal B.submodule B'.submodule ε x Y m)
    (hxJ : x ∈ B'.submodule) :
    ∃ y0 ∈ Y, y0 ∈ B.submodule ∧ (m y0 : ℕ) = 1 ∧
      ∀ y ∈ Y, y ∈ B.submodule → y = y0 := by
  obtain ⟨y0, hy0, j, hj, hcong⟩ := hY.exists_pow 0 (by
    simpa using B'.submodule.neg_mem hxJ)
  have hpow : ε ^ j * y0 ∈ B.submodule := by
    have := B.submodule.neg_mem hcong
    simpa using this
  have hy0I : y0 ∈ B.submodule := by
    have hmem := period_inv_pow_mem h hpow j
    have hcancel : (ε⁻¹) ^ j * ε ^ j = 1 := by
      rw [inv_pow]
      exact inv_mul_cancel₀ (pow_ne_zero _ h.ne_zero)
    simpa only [← mul_assoc, hcancel, one_mul] using hmem
  have hm0 : (m y0 : ℕ) = 1 := by
    by_contra hne
    have hgt : 1 < (m y0 : ℕ) := by omega
    have h01 := (hY.pow_injective y0 hy0 y0 hy0 0 (m y0).pos 1 hgt (by
      simpa using B.submodule.sub_mem hy0I (h.mul_mem hy0I))).2
    omega
  refine ⟨y0, hy0, hy0I, hm0, ?_⟩
  intro y hy hyI
  exact (hY.pow_injective y hy y0 hy0 0 (m y).pos 0 (m y0).pos (by
    simpa using B.submodule.sub_mem hyI hy0I)).1
private theorem orbit_nonintegral_values {B : PseudolatticeBasis F} {ε : K}
    (h : B.IsPeriod ε) {Z : Finset K} {m : K → ℕ+}
    (hZ : ∀ y ∈ Z, y ∉ B.submodule) :
    (∏ y ∈ Z, pseudolatticeDilog (h.pow (m y).pos) y) =
      etaMultiplier h.matrix ^ (∑ y ∈ Z, (m y : ℕ)) /
        ∏ y ∈ Z, sfModularCocycleReal' (B.characteristic y)
          (h.matrix ^ (m y : ℕ)) B.beta := by
  calc
    _ = ∏ y ∈ Z, etaMultiplier h.matrix ^ (m y : ℕ) /
        sfModularCocycleReal' (B.characteristic y)
          (h.matrix ^ (m y : ℕ)) B.beta := by
      apply Finset.prod_congr rfl
      intro y hy
      unfold pseudolatticeDilog
      rw [h.matrix_pow (m y).pos,
        finiteDilogValue_of_not_isIntegralIndex _ _
          ((B.isIntegralIndex_characteristic_iff y).not.mpr (hZ y hy)),
        etaMultiplier_pow_of_flt_eq_self (τ := B.tau) B.other_lt.ne
          h.flt_matrix (by
            change 1 < fltDenominator (h.matrix : (Matrix (Fin 2) (Fin 2) ℤ)) B.beta
            rw [h.fltDenominator_matrix]
            exact h.one_lt) (m y : ℕ)]
    _ = _ := by rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
open scoped Classical in
private theorem orbit_cocycle_zero {B B' : PseudolatticeBasis F} {ε x : K}
    (h : B.IsPeriod ε) (h' : B'.IsPeriod ε) (hle : B.submodule ≤ B'.submodule)
    (hx : (ε - 1) * x ∈ B'.submodule) {Y : Finset K} {m : K → ℕ+}
    (hY : IsOrbitTransversal B.submodule B'.submodule ε x Y m)
    (hxJ : x ∈ B'.submodule) {y0 : K} (hy0I : y0 ∈ B.submodule)
    (huniq : ∀ y ∈ Y, y ∈ B.submodule → y = y0) :
    (∏ y ∈ Y.erase y0,
      sfModularCocycleReal' (B.characteristic y) (h.matrix ^ (m y : ℕ)) B.beta) =
        etaMultiplier h'.matrix / etaMultiplier h.matrix := by
  classical
  obtain ⟨T, hT⟩ := B.exists_isQuotientTransversal hle
  obtain ⟨M, hdet, hM⟩ := B.exists_inclusionMatrix hle
  let S := T.image fun t => B.characteristic (x + t)
  let R := Y.image B.characteristic
  let mR : (Fin 2 → ℚ) → ℕ+ :=
    fun s => m (B.scale * fracSymplecticFormRat s B.tau)
  have hlift (y : K) : B.scale * fracSymplecticFormRat (B.characteristic y) B.tau = y := by
    rw [B.fracSymplecticFormRat_characteristic]
    exact mul_div_cancel₀ y B.scale_ne_zero
  have hS : IsPreimageTransversal M (B'.characteristic x) S :=
    characteristic_preimageTransversal hdet hM hT x
  have hR : IsOrbitDecomposition h.matrix S R mR :=
    orbit_characteristic_decomposition h h' hle hx hY hT
  let f : ℕ := M.det.toNat
  have hf : 0 < f := by omega
  have hGf : M ∈ Gf (f : ℤ) := mem_Gf_det_toNat hdet
  have hjC : 0 < fltDenominator (h.matrix : (Matrix (Fin 2) (Fin 2) ℤ)) B.beta :=
    zero_lt_one.trans h.isAttractiveFixedPoint.one_lt_fltDenominator
  have hYfilter : (Y.filter fun y => y ∉ B.submodule) = Y.erase y0 := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hy, hnon⟩
      exact ⟨fun heq => hnon (heq ▸ hy0I), hy⟩
    · rintro ⟨hne, hy⟩
      exact ⟨hy, fun hyI => hne (huniq y hy hyI)⟩
  have hRfilter : (R.filter fun r => ¬ IsIntegralIndex r) =
      (Y.erase y0).image B.characteristic := by
    rw [Finset.filter_image]
    change (Y.filter fun y => ¬ IsIntegralIndex (B.characteristic y)).image
      B.characteristic = (Y.erase y0).image B.characteristic
    simp only [B.isIntegralIndex_characteristic_iff, hYfilter]
  have hrJ := (B'.isIntegralIndex_characteristic_iff x).mpr hxJ
  have hS0 : IsPreimageTransversal M 0 S :=
    hS.of_isIntegralIndex_sub (by simpa only [sub_zero] using hrJ)
  have hrel := prod_sfModularCocycleReal'_orbits_preimage_zero hf hGf
    (h.inclusionMatrix_mul h' hM) B.beta_irrational h.flt_matrix hjC
    (B.fltDenominator_pos_of_inclusion hdet hM) hS0 hR.nonintegral
  rw [hRfilter, Finset.prod_image (characteristic_injective B).injOn] at hrel
  simpa only [mR, hlift] using hrel
private theorem orbit_cocycle_nonzero {B B' : PseudolatticeBasis F} {ε x : K}
    (h : B.IsPeriod ε) (h' : B'.IsPeriod ε) (hle : B.submodule ≤ B'.submodule)
    (hx : (ε - 1) * x ∈ B'.submodule) {Y : Finset K} {m : K → ℕ+}
    (hY : IsOrbitTransversal B.submodule B'.submodule ε x Y m)
    (hxJ : x ∉ B'.submodule) :
    sfModularCocycleReal' (B'.characteristic x) h'.matrix B'.beta =
      ∏ y ∈ Y, sfModularCocycleReal' (B.characteristic y)
        (h.matrix ^ (m y : ℕ)) B.beta := by
  classical
  obtain ⟨T, hT⟩ := B.exists_isQuotientTransversal hle
  obtain ⟨M, hdet, hM⟩ := B.exists_inclusionMatrix hle
  let S := T.image fun t => B.characteristic (x + t)
  let R := Y.image B.characteristic
  let mR : (Fin 2 → ℚ) → ℕ+ :=
    fun s => m (B.scale * fracSymplecticFormRat s B.tau)
  have hlift (y : K) : B.scale * fracSymplecticFormRat (B.characteristic y) B.tau = y := by
    rw [B.fracSymplecticFormRat_characteristic]
    exact mul_div_cancel₀ y B.scale_ne_zero
  have hS : IsPreimageTransversal M (B'.characteristic x) S :=
    characteristic_preimageTransversal hdet hM hT x
  have hR : IsOrbitDecomposition h.matrix S R mR :=
    orbit_characteristic_decomposition h h' hle hx hY hT
  let f : ℕ := M.det.toNat
  have hf : 0 < f := by omega
  have hGf : M ∈ Gf (f : ℤ) := mem_Gf_det_toNat hdet
  have hjC : 0 < fltDenominator (h.matrix : (Matrix (Fin 2) (Fin 2) ℤ)) B.beta :=
    zero_lt_one.trans h.isAttractiveFixedPoint.one_lt_fltDenominator
  have hrJ := (B'.isIntegralIndex_characteristic_iff x).not.mpr hxJ
  have hA := (h'.mem_gammaSubgroup_characteristic_iff x).mpr hx
  have hrel := sfModularCocycleRealTotal_eq_prod_orbits_of_mem_Gf hf hGf hrJ
    (h.inclusionMatrix_mul h' hM) hA B.beta_irrational h.flt_matrix hjC
    (B.fltDenominator_pos_of_inclusion hdet hM) hS hR
  rw [← B.beta_eq_flt_of_inclusion hdet hM,
    ← sfModularCocycleReal'_of_mem hA B'.beta] at hrel
  rw [Finset.prod_image (characteristic_injective B).injOn] at hrel
  simpa only [R, mR, hlift] using hrel
theorem pseudolatticeDilog_orbit_distribution {B B' : PseudolatticeBasis F} {ε : K}
    (h : B.IsPeriod ε) (h' : B'.IsPeriod ε) (hle : B.submodule ≤ B'.submodule) {x : K}
    (hx : (ε - 1) * x ∈ B'.submodule) {Y : Finset K} {m : K → ℕ+}
    (hY : IsOrbitTransversal B.submodule B'.submodule ε x Y m) :
    etaMultiplier h.matrix ^ (∑ y ∈ Y, (m y : ℕ)) / etaMultiplier h'.matrix *
        pseudolatticeDilog h' x =
      ∏ y ∈ Y, pseudolatticeDilog (h.pow (m y).pos) y := by
  classical
  by_cases hxJ : x ∈ B'.submodule
  · obtain ⟨y0, hy0, hy0I, hm0, huniq⟩ := hY.zero_orbit h hxJ
    have hprodC := orbit_cocycle_zero h h' hle hx hY hxJ hy0I huniq
    have hyI : ∀ y ∈ Y.erase y0, y ∉ B.submodule := by
      intro y hy hyI
      exact (Finset.mem_erase.mp hy).1 (huniq y (Finset.mem_erase.mp hy).2 hyI)
    have hEY := orbit_nonintegral_values h (m := m) hyI
    have hsum : (∑ y ∈ Y, (m y : ℕ)) =
        (∑ y ∈ Y.erase y0, (m y : ℕ)) + 1 := by
      calc
        _ = (∑ y ∈ Y.erase y0, (m y : ℕ)) + (m y0 : ℕ) :=
          (Finset.sum_erase_add Y (fun y => (m y : ℕ)) hy0).symm
        _ = _ := by rw [hm0]
    have hval0 : pseudolatticeDilog (h.pow (m y0).pos) y0 =
        (Real.sqrt ((realEmbeddingAt K F.place) ε) : ℂ) := by
      rw [pseudolatticeDilog_of_mem (h.pow (m y0).pos) hy0I]
      simp only [hm0, pow_one]
    rw [← Finset.prod_erase_mul Y (fun y => pseudolatticeDilog (h.pow (m y).pos) y)
      hy0, hEY, hval0, pseudolatticeDilog_of_mem h' hxJ, hprodC, hsum, pow_succ]
    field_simp [etaMultiplier_ne_zero h.matrix, etaMultiplier_ne_zero h'.matrix]
  · have hrJ := (B'.isIntegralIndex_characteristic_iff x).not.mpr hxJ
    have hprodC := orbit_cocycle_nonzero h h' hle hx hY hxJ
    have hyI : ∀ y ∈ Y, y ∉ B.submodule := by
      intro y hy hyI
      apply hxJ
      have := hY.sub_mem y hy
      have hyJ := hle hyI
      convert B'.submodule.sub_mem hyJ this using 1
      ring
    have hEY := orbit_nonintegral_values h (m := m) hyI
    have hEJ : pseudolatticeDilog h' x =
        etaMultiplier h'.matrix /
          sfModularCocycleReal' (B'.characteristic x) h'.matrix B'.beta :=
      finiteDilogValue_of_not_isIntegralIndex h'.matrix B'.beta hrJ
    rw [hEY, hEJ, hprodC]
    field_simp [etaMultiplier_ne_zero h'.matrix]
open scoped Classical in
private theorem IsQuotientTransversal.orbit_one {B B' : PseudolatticeBasis F} {ε x : K}
    (hJ : ∀ y ∈ B'.submodule, (ε - 1) * y ∈ B.submodule)
    {T : Finset K} (hT : IsQuotientTransversal B.submodule B'.submodule T)
    (hx : (ε - 1) * x ∈ B.submodule) :
    IsOrbitTransversal B.submodule B'.submodule ε x (T.image (x + ·))
      (fun _ : K => (1 : ℕ+)) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
    simpa only [add_sub_cancel_left] using hT.mem t ht
  · intro y hy
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
    have hsum := B.submodule.add_mem hx (hJ t (hT.mem t ht))
    convert hsum using 1
    norm_num
    ring
  · intro z hz
    obtain ⟨t, ht, hzt⟩ := hT.exists_mem (z - x) hz
    refine ⟨x + t, Finset.mem_image.mpr ⟨t, ht, rfl⟩, 0, by simp, ?_⟩
    simpa only [pow_zero, one_mul] using (by convert hzt using 1; ring :
      z - (x + t) ∈ B.submodule)
  · intro y hy y' hy' j hj j' hj' hcong
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨t', ht', rfl⟩ := Finset.mem_image.mp hy'
    have hj0 : j = 0 := by simpa using hj
    have hj'0 : j' = 0 := by simpa using hj'
    subst j
    subst j'
    have htt : t - t' ∈ B.submodule := by
      convert hcong using 1; simp
    exact ⟨congrArg (x + ·) (hT.eq_of_sub_mem t ht t' ht' htt), rfl⟩
theorem pseudolatticeDilog_distribution {B B' : PseudolatticeBasis F} {ε : K}
    (h : B.IsPeriod ε) (hle : B.submodule ≤ B'.submodule)
    (hJ : ∀ y ∈ B'.submodule, (ε - 1) * y ∈ B.submodule) {T : Finset K}
    (hT : IsQuotientTransversal B.submodule B'.submodule T) {x : K}
    (hx : (ε - 1) * x ∈ B.submodule) :
    let h' := h.of_le hle hJ
    etaMultiplier h.matrix ^ T.card / etaMultiplier h'.matrix * pseudolatticeDilog h' x =
      ∏ t ∈ T, pseudolatticeDilog h (x + t) := by
  classical
  let h' := h.of_le hle hJ
  let Y := T.image (x + ·)
  let m : K → ℕ+ := fun _ => 1
  have hY : IsOrbitTransversal B.submodule B'.submodule ε x Y m :=
    hT.orbit_one hJ hx
  have horbit := pseudolatticeDilog_orbit_distribution h h' hle (hle hx) hY
  have hinj : Set.InjOn (x + ·) T := fun t _ u _ heq => add_left_cancel heq
  rw [Finset.sum_image hinj, Finset.prod_image hinj] at horbit
  have hsum : (∑ t ∈ T, (m (x + t) : ℕ)) = T.card := by simp [m]
  rw [hsum] at horbit
  convert horbit using 1
  apply Finset.prod_congr rfl
  intro t ht
  have hxt : (ε - 1) * (x + t) ∈ B.submodule := by
    have hsum := B.submodule.add_mem hx (hJ t (hT.mem t ht))
    convert hsum using 1; ring
  change pseudolatticeDilog h (x + t) = pseudolatticeDilog (h.pow one_pos) (x + t)
  rw [pseudolatticeDilog_pow_period h one_pos hxt, pow_one]
end SIC
end
end

section
noncomputable section
open scoped MatrixGroups NumberField
namespace SIC
variable {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
variable {F : RealQuadraticFieldData K} {B : PseudolatticeBasis F} {ε : K}
private theorem PseudolatticeBasis.exists_nat_mul_mem (B : PseudolatticeBasis F) (y : K) :
    ∃ n : ℕ, 0 < n ∧ (n : K) * y ∈ B.submodule := by
  let r := B.characteristic y
  obtain ⟨n, hn, hcoords⟩ := exists_natCast_mul_eq_intCast (B.characteristic y)
  refine ⟨n, hn, ?_⟩
  apply (B.mem_submodule_iff _).mpr
  refine ⟨(n : ℚ) • r, ?_, ?_⟩
  · intro i
    obtain ⟨m, hm⟩ := hcoords i
    exact ⟨m, by simpa [r, Pi.smul_apply, smul_eq_mul] using hm⟩
  · rw [fracSymplecticFormRat_smul, B.fracSymplecticFormRat_characteristic]
    push_cast
    field_simp [B.scale_ne_zero]
private theorem PseudolatticeBasis.exists_nat_mul_pair_mem (B : PseudolatticeBasis F)
    (y z : K) : ∃ n : ℕ, 0 < n ∧ (n : K) * y ∈ B.submodule ∧
      (n : K) * z ∈ B.submodule := by
  obtain ⟨m, hm, hy⟩ := B.exists_nat_mul_mem y
  obtain ⟨n, hn, hz⟩ := B.exists_nat_mul_mem z
  refine ⟨m * n, Nat.mul_pos hm hn, ?_, ?_⟩
  · have h := B.submodule.smul_mem (n : ℤ) hy
    convert h using 1; simp only [zsmul_eq_mul, Int.cast_natCast, Nat.cast_mul]; ring
  · have h := B.submodule.smul_mem (m : ℤ) hz
    convert h using 1; simp only [zsmul_eq_mul, Int.cast_natCast, Nat.cast_mul]; ring
private theorem PseudolatticeBasis.exists_conductor_generators (B : PseudolatticeBasis F) :
    ∃ c : ℕ, 0 < c ∧ ∀ i,
      (c : K) * (NumberField.RingOfIntegers.basis K i : K) * (B.scale * B.tau) ∈ B.submodule ∧
      (c : K) * (NumberField.RingOfIntegers.basis K i : K) * B.scale ∈ B.submodule := by
  classical
  let b := NumberField.RingOfIntegers.basis K
  have hgen : ∀ i, ∃ n : ℕ, 0 < n ∧
      (n : K) * (b i : K) * (B.scale * B.tau) ∈ B.submodule ∧
      (n : K) * (b i : K) * B.scale ∈ B.submodule := by
    intro i
    obtain ⟨n, hn, h₀, h₁⟩ := B.exists_nat_mul_pair_mem
      ((b i : K) * (B.scale * B.tau)) ((b i : K) * B.scale)
    exact ⟨n, hn, by simpa only [mul_assoc] using h₀,
      by simpa only [mul_assoc] using h₁⟩
  choose n hn hn₀ hn₁ using hgen
  let c := ∏ i, n i
  have hc : 0 < c := Finset.prod_pos fun i _ => hn i
  have hmultiple (i) : n i ∣ c := by
    simpa [c] using Finset.dvd_prod_of_mem n (Finset.mem_univ i)
  have h₀ (i) : (c : K) * (b i : K) * (B.scale * B.tau) ∈ B.submodule := by
    obtain ⟨k, hk⟩ := hmultiple i
    have h := B.submodule.smul_mem (k : ℤ) (hn₀ i)
    rw [hk]
    convert h using 1; simp only [zsmul_eq_mul, Int.cast_natCast, Nat.cast_mul]; ring
  have h₁ (i) : (c : K) * (b i : K) * B.scale ∈ B.submodule := by
    obtain ⟨k, hk⟩ := hmultiple i
    have h := B.submodule.smul_mem (k : ℤ) (hn₁ i)
    rw [hk]
    convert h using 1; simp only [zsmul_eq_mul, Int.cast_natCast, Nat.cast_mul]; ring
  exact ⟨c, hc, fun i => ⟨h₀ i, h₁ i⟩⟩
private theorem PseudolatticeBasis.conductor_on_generators (B : PseudolatticeBasis F)
    (c : ℕ) (a : 𝓞 K)
    (h₀ : (c : K) * (a : K) * (B.scale * B.tau) ∈ B.submodule)
    (h₁ : (c : K) * (a : K) * B.scale ∈ B.submodule)
    (y : K) (hy : y ∈ B.submodule) :
    (c : K) * (a : K) * y ∈ B.submodule := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
      rcases hy with h | h
      · rw [h]; exact h₀
      · rw [h]; exact h₁
  | zero => simp
  | add y z hy hz ihy ihz =>
      convert B.submodule.add_mem ihy ihz using 1; ring
  | smul m y hy ih =>
      convert B.submodule.smul_mem m ih using 1; simp only [zsmul_eq_mul]; ring
private theorem PseudolatticeBasis.exists_conductor (B : PseudolatticeBasis F) :
    ∃ c : ℕ, 0 < c ∧ ∀ a : 𝓞 K, ∀ x ∈ B.submodule,
      (c : K) * (a : K) * x ∈ B.submodule := by
  classical
  let b := NumberField.RingOfIntegers.basis K
  obtain ⟨c, hc, hgen⟩ := B.exists_conductor_generators
  refine ⟨c, hc, ?_⟩
  intro a x hx
  have hbasis (i) : (c : K) * (b i : K) * x ∈ B.submodule :=
    B.conductor_on_generators c (b i) (hgen i).1 (hgen i).2 x hx
  have ha : (a : K) = ∑ i, ((b.repr a i : ℤ) : K) * (b i : K) := by
    have h := congrArg (fun z : 𝓞 K => (z : K)) (b.sum_repr a).symm
    simpa only [map_sum, map_zsmul, zsmul_eq_mul, map_mul, map_intCast] using h
  rw [ha]
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Submodule.sum_mem
  intro i _
  have h := B.submodule.smul_mem (b.repr a i) (hbasis i)
  convert h using 1; simp only [zsmul_eq_mul]; ring
theorem PseudolatticeBasis.IsPeriod.exists_modulus_mul_mem (h : B.IsPeriod ε) :
    ∃ M : ℕ, 0 < M ∧ ∀ a : 𝓞 K, ∀ x : K, (ε - 1) * x ∈ B.submodule →
      (M : K) * (a : K) * x ∈ B.submodule := by
  obtain ⟨c, hc, hconductor⟩ := B.exists_conductor
  let N := finiteDilogOrder h.matrix
  refine ⟨c * N, Nat.mul_pos hc (finiteDilogOrder_pos h.isAttractiveFixedPoint), ?_⟩
  intro a x hx
  have hNx : (N : K) * x ∈ B.submodule := by
    apply (B.mem_submodule_iff _).mpr
    refine ⟨(N : ℚ) • B.characteristic x, ?_, ?_⟩
    · change IsIntegralIndex (fun i => (N : ℚ) * B.characteristic x i)
      exact h.isIntegralIndex_order_mul_characteristic hx
    · rw [fracSymplecticFormRat_smul, B.fracSymplecticFormRat_characteristic]
      push_cast
      field_simp [B.scale_ne_zero]
  have h := hconductor a ((N : K) * x) hNx
  convert h using 1; simp only [Nat.cast_mul]; ring
theorem pseudolatticeDilog_inv_smul (h : B.IsPeriod ε) {α : K} (hα : F.IsTotallyPositive α)
    {x y : K} (hy : (ε - 1) * y ∈ B.submodule) (hαx : α * x - y ∈ B.submodule) :
    pseudolatticeDilog (h.smul α⁻¹ hα.inv) x = pseudolatticeDilog h y := by
  have hα0 := hα.ne_zero
  have heq : α⁻¹ * (α * x) = x := by simp [hα0]
  calc
    _ = pseudolatticeDilog h (α * x) := by
      simpa only [heq] using pseudolatticeDilog_smul h hα.inv (α * x)
    _ = pseudolatticeDilog h y := by
      apply pseudolatticeDilog_congr h hy
      simpa only [neg_sub] using B.submodule.neg_mem hαx
private theorem PseudolatticeBasis.inv_smul_basis_vector (B : PseudolatticeBasis F)
    {a : K} (ha : F.IsTotallyPositive a) {M : (Matrix (Fin 2) (Fin 2) ℤ)}
    (hM : IsPairMap M B.tau a B.tau) (i : Fin 2) :
    (B.basis i : K) =
      (M i 0 : K) * ((B.smul a⁻¹ ha.inv).basis 0 : K) +
        (M i 1 : K) * ((B.smul a⁻¹ ha.inv).basis 1 : K) := by
  have ha0 := ha.ne_zero
  fin_cases i
  · simp only [PseudolatticeBasis.coe_basis, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    change B.scale * B.tau = (M 0 0 : K) * ((a⁻¹ * B.scale) * B.tau) +
      (M 0 1 : K) * (a⁻¹ * B.scale)
    calc
      B.scale * B.tau = (a⁻¹ * B.scale) * (a * B.tau) := by field_simp [ha0]
      _ = _ := by rw [← hM.first_row]; ring
  · simp only [PseudolatticeBasis.coe_basis, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    change B.scale = (M 1 0 : K) * ((a⁻¹ * B.scale) * B.tau) +
      (M 1 1 : K) * (a⁻¹ * B.scale)
    calc
      B.scale = (a⁻¹ * B.scale) * a := by field_simp [ha0]
      _ = _ := by rw [← hM.denominator_eq]; simp only [fltDenominator]; ring
private theorem PseudolatticeBasis.inv_smul_basis_matrix (B : PseudolatticeBasis F)
    {a : K} (ha : F.IsTotallyPositive a)
    (hle : B.submodule ≤ (B.smul a⁻¹ ha.inv).submodule)
    {M : (Matrix (Fin 2) (Fin 2) ℤ)} (hM : IsPairMap M B.tau a B.tau) :
    (B.smul a⁻¹ ha.inv).basis.toMatrix
      (fun i => ⟨(B.basis i : K), hle (B.basis i).property⟩) = M.transpose := by
  let J := B.smul a⁻¹ ha.inv
  let v : Fin 2 → J.submodule := fun i =>
    ⟨(B.basis i : K), hle (B.basis i).property⟩
  have hrepr (i : Fin 2) : J.basis.repr (v i) = fun j => M i j := by
    have hv : v i = ∑ j : Fin 2, (M i j) • J.basis j := by
      apply Subtype.ext
      simpa [v, Fin.sum_univ_two, zsmul_eq_mul] using B.inv_smul_basis_vector ha hM i
    rw [hv, J.basis.repr_sum_self]
  have hmatrix : J.basis.toMatrix v = M.transpose := by
    ext i j
    simp [Module.Basis.toMatrix_apply, hrepr j]
  exact hmatrix
theorem PseudolatticeBasis.relIndex_inv_smul (B : PseudolatticeBasis F) {a : K}
    (ha : F.IsTotallyPositive a) (hmem : ∀ x ∈ B.submodule, a * x ∈ B.submodule)
    {m : ℕ} (hnorm : Algebra.norm ℚ a = m) :
    B.submodule.toAddSubgroup.relIndex (B.smul a⁻¹ ha.inv).submodule.toAddSubgroup = m := by
  let J := B.smul a⁻¹ ha.inv
  have ha0 := ha.ne_zero
  have hle : B.submodule ≤ J.submodule := by
    intro x hx
    apply (B.mem_smul_submodule_iff ha.inv x).mpr
    refine ⟨a * x, hmem x hx, ?_⟩
    simp [ha0]
  have hfirst : (a * B.scale) * B.tau ∈ B.submodule := by
    convert hmem (B.scale * B.tau) (Submodule.subset_span (by simp)) using 1; ring
  have hsecond : a * B.scale ∈ B.submodule :=
    hmem B.scale (Submodule.subset_span (by simp))
  obtain ⟨M, hM⟩ := exists_pairMap_of_mem_span B.scale_ne_zero hfirst hsecond
  have hj : (a * B.scale) / B.scale = a := by field_simp [B.scale_ne_zero]
  rw [hj] at hM
  have hdiff : 0 < realEmbeddingAt K F.place B.tau -
      realEmbeddingAt K F.otherPlace B.tau := sub_pos.mpr B.other_lt
  have hdetR : (M.det : ℝ) = realEmbeddingAt K F.place a *
      realEmbeddingAt K F.otherPlace a := by
    exact mul_right_cancel₀ hdiff.ne' (hM.det_mul_sub_eq F)
  have hdetZ : M.det = (m : ℤ) := by
    have h := hdetR.trans (F.mul_realEmbeddingAt_otherPlace_eq_norm a)
    rw [hnorm] at h
    have h' : (M.det : ℝ) = (m : ℝ) := by simpa using h
    exact_mod_cast h'
  let v : Fin 2 → J.submodule := fun i =>
    ⟨(B.basis i : K), hle (B.basis i).property⟩
  have hmatrix : J.basis.toMatrix v = M.transpose :=
    B.inv_smul_basis_matrix ha hle hM
  have hidx := AddSubgroup.relIndex_eq_natAbs_det B.submodule.toAddSubgroup
    J.submodule.toAddSubgroup hle B.basis J.basis
  change B.submodule.toAddSubgroup.relIndex J.submodule.toAddSubgroup =
    (J.basis.det v).natAbs at hidx
  rw [Module.Basis.det_apply, hmatrix, Matrix.det_transpose, hdetZ] at hidx
  simpa using hidx
private theorem PseudolatticeBasis.mem_inv_smul_iff (B : PseudolatticeBasis F) {a : K}
    (ha : F.IsTotallyPositive a) (y : K) :
    y ∈ (B.smul a⁻¹ ha.inv).submodule ↔ a * y ∈ B.submodule := by
  rw [B.mem_smul_submodule_iff ha.inv]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa [ha.ne_zero] using hx
  · intro hy
    exact ⟨a * y, hy, by simp [ha.ne_zero]⟩
private theorem PseudolatticeBasis.inv_smul_inter_le (B : PseudolatticeBasis F)
    {α δ : K} (hα : F.IsTotallyPositive α) (hδ : F.IsTotallyPositive δ)
    {p : ℕ} {t : ℤ} (hprod : α * δ = (p : K)) (hsum : α + δ = (t : K))
    (hδI : ∀ x ∈ B.submodule, δ * x ∈ B.submodule)
    (u v : ℤ) (huvK : (u : K) * (t : K) + (v : K) * (p : K) = 1) :
    (B.smul α⁻¹ hα.inv).submodule ⊓ (B.smul δ⁻¹ hδ.inv).submodule ≤ B.submodule := by
  let J₀ := B.smul α⁻¹ hα.inv
  let J₁ := B.smul δ⁻¹ hδ.inv
  intro y hy
  have hαy : α * y ∈ B.submodule := (B.mem_inv_smul_iff hα y).mp hy.1
  have hδy : δ * y ∈ B.submodule := (B.mem_inv_smul_iff hδ y).mp hy.2
  have hty : (t : K) * y ∈ B.submodule := by
    have heq : (t : K) * y = α * y + δ * y := by rw [← add_mul, hsum]
    exact heq.symm ▸ B.submodule.add_mem hαy hδy
  have hpy : (p : K) * y ∈ B.submodule := by
    have h := hδI (α * y) hαy
    change δ * (α * y) ∈ B.submodule at h
    have heq : δ * (α * y) = (p : K) * y := by
      rw [← mul_assoc, mul_comm δ α, hprod]
    exact heq ▸ h
  have h := B.submodule.add_mem (B.submodule.smul_mem u hty)
    (B.submodule.smul_mem v hpy)
  have heq : y = u • ((t : K) * y) + v • ((p : K) * y) := by
    simp only [zsmul_eq_mul]
    calc
      y = (1 : K) * y := by ring
      _ = ((u : K) * (t : K) + (v : K) * (p : K)) * y := by rw [huvK]
      _ = _ := by ring
  exact heq.symm ▸ h
private theorem PseudolatticeBasis.inv_smul_mem_sup (B : PseudolatticeBasis F)
    {α δ : K} (hα : F.IsTotallyPositive α) (hδ : F.IsTotallyPositive δ)
    {p : ℕ} {t : ℤ} (hprod : α * δ = (p : K)) (hsum : α + δ = (t : K))
    (hδI : ∀ x ∈ B.submodule, δ * x ∈ B.submodule)
    (u v : ℤ) (huvK : (u : K) * (t : K) + (v : K) * (p : K) = 1)
    (y : K) (hpy : (p : K) * y ∈ B.submodule) :
    y ∈ (B.smul α⁻¹ hα.inv).submodule ⊔ (B.smul δ⁻¹ hδ.inv).submodule := by
  let J₀ := B.smul α⁻¹ hα.inv
  let J₁ := B.smul δ⁻¹ hδ.inv
  let y₀ := (u : K) * δ * y
  let y₁ := (u : K) * α * y + (v : K) * (p : K) * y
  have hy₀ : y₀ ∈ J₀.submodule := by
    apply (B.mem_inv_smul_iff hα y₀).mpr
    have h := B.submodule.smul_mem u hpy
    have heq : α * y₀ = u • ((p : K) * y) := by
      dsimp [y₀]
      simp only [zsmul_eq_mul]
      rw [← hprod]
      ring
    exact heq.symm ▸ h
  have hy₁ : y₁ ∈ J₁.submodule := by
    apply (B.mem_inv_smul_iff hδ y₁).mpr
    have hδpy : δ * ((p : K) * y) ∈ B.submodule := hδI ((p : K) * y) hpy
    have h := B.submodule.add_mem (B.submodule.smul_mem u hpy)
      (B.submodule.smul_mem v hδpy)
    have heq : δ * y₁ = u • ((p : K) * y) + v • (δ * ((p : K) * y)) := by
      dsimp [y₁]
      simp only [zsmul_eq_mul]
      rw [← hprod]
      ring
    exact heq.symm ▸ h
  apply Submodule.mem_sup.mpr
  refine ⟨y₀, hy₀, y₁, hy₁, ?_⟩
  dsimp [y₀, y₁]
  calc
    (u : K) * δ * y + ((u : K) * α * y + (v : K) * (p : K) * y) =
        ((u : K) * (α + δ) + (v : K) * (p : K)) * y := by ring
    _ = ((u : K) * (t : K) + (v : K) * (p : K)) * y := by rw [hsum]
    _ = y := by rw [huvK]; ring
private theorem PseudolatticeBasis.split_pair_of_data (B : PseudolatticeBasis F)
    {p : ℕ} {α δ : K} (hα : F.IsTotallyPositive α) (hδ : F.IsTotallyPositive δ)
    (hNα : Algebra.norm ℚ α = p) (hNδ : Algebra.norm ℚ δ = p)
    {t : ℤ} (hprod : α * δ = (p : K)) (hsum : α + δ = (t : K))
    (u v : ℤ) (huvK : (u : K) * (t : K) + (v : K) * (p : K) = 1)
    (hαI : ∀ x ∈ B.submodule, α * x ∈ B.submodule)
    (hδI : ∀ x ∈ B.submodule, δ * x ∈ B.submodule) :
    IsSplitLinePair p B.submodule
      ![(B.smul α⁻¹ hα.inv).submodule, (B.smul δ⁻¹ hδ.inv).submodule] := by
  let J₀ := B.smul α⁻¹ hα.inv
  let J₁ := B.smul δ⁻¹ hδ.inv
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · intro y hy
      exact (B.mem_inv_smul_iff hα y).mpr (hαI y hy)
    · intro y hy
      exact (B.mem_inv_smul_iff hδ y).mpr (hδI y hy)
  · intro i
    fin_cases i
    · exact B.relIndex_inv_smul hα hαI hNα
    · exact B.relIndex_inv_smul hδ hδI hNδ
  · exact B.inv_smul_inter_le hα hδ hprod hsum hδI u v huvK
  · exact B.inv_smul_mem_sup hα hδ hprod hsum hδI u v huvK
  · intro i a ha y hy
    fin_cases i
    · apply (B.mem_inv_smul_iff hα (a * y)).mpr
      have h := ha (α * y) ((B.mem_inv_smul_iff hα y).mp hy)
      convert h using 1; ring
    · apply (B.mem_inv_smul_iff hδ (a * y)).mpr
      have h := ha (δ * y) ((B.mem_inv_smul_iff hδ y).mp hy)
      convert h using 1; ring
theorem isSplitLinePair_inv_smul {p : ℕ} [Fact p.Prime] {α : K} (hα : F.IsTotallyPositive α)
    (hnorm : Algebra.norm ℚ α = p) {t : ℤ} (htr : Algebra.trace ℚ K α = t)
    (hpt : ¬ (p : ℤ) ∣ t) (hαI : ∀ x ∈ B.submodule, α * x ∈ B.submodule)
    (hα'I : ∀ x ∈ B.submodule, ((Algebra.trace ℚ K α : K) - α) * x ∈ B.submodule) :
    IsSplitLinePair p B.submodule fun i =>
      (![B.smul α⁻¹ hα.inv,
        B.smul ((Algebra.trace ℚ K α : K) - α)⁻¹ hα.trace_sub.inv] i).submodule := by
  let δ : K := (Algebra.trace ℚ K α : K) - α
  have hδ : F.IsTotallyPositive δ := hα.trace_sub
  have hprod : α * δ = (p : K) := by
    have hs := sq_eq_trace_mul_sub_norm F.finrank_eq_two α
    rw [hnorm] at hs
    push_cast at hs
    dsimp [δ]
    linear_combination -hs
  have htrK : (Algebra.trace ℚ K α : K) = (t : K) := by exact_mod_cast htr
  have hsum : α + δ = (t : K) := by dsimp [δ]; rw [htrK]; ring
  have hnormδ : Algebra.norm ℚ δ = p := by
    simpa only [δ] using (F.norm_trace_sub α).trans hnorm
  have hbez : ∃ u v : ℤ, u * t + v * (p : ℤ) = 1 := by
    have hp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
    exact (isCoprime_comm.mp (hp.coprime_iff_not_dvd.mpr hpt))
  obtain ⟨u, v, huv⟩ := hbez
  have huvK : (u : K) * (t : K) + (v : K) * (p : K) = 1 := by exact_mod_cast huv
  have hδI : ∀ x ∈ B.submodule, δ * x ∈ B.submodule := hα'I
  have hpair := B.split_pair_of_data hα hδ hnorm hnormδ hprod hsum u v huvK hαI hδI
  convert hpair using 1
  funext i
  fin_cases i <;> rfl
end SIC
end
end
