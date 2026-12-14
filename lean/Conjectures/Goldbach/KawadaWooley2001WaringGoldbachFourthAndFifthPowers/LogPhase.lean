import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.PrimePowerGauss
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.DyadicAbel

namespace KawadaWooley
open Finset MeasureTheory KawadaGauss
noncomputable section

def oscillation (m : ℕ) (β x : ℝ) : ℂ := phase (β*x^(m+1))

private def oscillationDeriv (m : ℕ) (β x : ℝ) : ℂ :=
  2*(Real.pi : ℂ)*Complex.I*(β : ℂ)*(m+1 : ℂ)*(x : ℂ)^m * oscillation m β x

private theorem oscillation_deriv (m : ℕ) (β x : ℝ) :
    HasDerivAt (oscillation m β) (oscillationDeriv m β x) x := by
  have hd := ((hasDerivAt_pow (m+1) x).const_mul β).ofReal_comp
  have h := (hd.const_mul (2 * (Real.pi : ℂ) * Complex.I)).cexp
  convert h using 1
  · rfl
  · simp [oscillation,oscillationDeriv,phase]
    ring

def logPhase (m : ℕ) (β x : ℝ) : ℂ := oscillation m β x / (Real.log x : ℂ)

private def logPhaseDeriv (m : ℕ) (β x : ℝ) : ℂ :=
  oscillationDeriv m β x / (Real.log x : ℂ) -
    oscillation m β x * (x : ℂ)⁻¹ / (Real.log x : ℂ)^2

private theorem logPhase_deriv (m : ℕ) (β : ℝ) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (logPhase m β) (logPhaseDeriv m β x) x := by
  have hlog := (Real.hasDerivAt_log ((show 0 < x by linarith).ne')).ofReal_comp
  have hne : (Real.log x : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos hx).ne'
  have h := (oscillation_deriv m β x).div hlog hne
  convert h using 1
  · rfl
  · unfold logPhaseDeriv
    push_cast
    field_simp

private theorem norm_oscillation (m : ℕ) (β x : ℝ) : ‖oscillation m β x‖=1 := by
  have hh (y : ℝ) : ‖phase y‖ = 1 := by simp [phase,Complex.norm_exp]
  exact hh _

/-- Abel summation on a dyadic interval for the unweighted prime kernel.
An estimate for prime logarithms can thus be used without changing the model integral. -/
theorem log_phase_discrepancy (m : ℕ) {P E β : ℝ} (hP : 1 < P) (hlogP : 1 ≤ Real.log P)
    (w : ℕ → ℂ) (d : ℂ)
    (herr : ∀ x ∈ Set.Icc P (2*P), ‖(∑ n ∈ Icc 0 ⌊x⌋₊, w n) - d*x‖ ≤ E) :
    ‖(∑ n ∈ Ioc ⌊P⌋₊ ⌊2*P⌋₊, logPhase m β n * w n) -
      d * ∫ x in P..(2*P), logPhase m β x‖ ≤
        E*(3 + 2*Real.pi*|β| * (m+1 : ℝ)*(2*P)^m*P) := by
  have hp : 0 < P := by linarith
  let C := 2*Real.pi*|β| * (m+1 : ℝ)*(2*P)^m
  have hlog (x : ℝ) (hx : x ∈ Set.Icc P (2*P)) : 1 ≤ Real.log x :=
    hlogP.trans (Real.log_le_log hp hx.1)
  have hne (x : ℝ) (hx : x ∈ Set.Icc P (2*P)) : (Real.log x : ℂ) ≠ 0 := by
    exact_mod_cast (lt_of_lt_of_le zero_lt_one (hlog x hx)).ne'
  have hoContinuous : Continuous (oscillation m β) := by unfold oscillation phase; fun_prop
  have hdContinuous : Continuous (oscillationDeriv m β) := by unfold oscillationDeriv; fun_prop
  have hlContinuous : ContinuousOn (fun x : ℝ => (Real.log x : ℂ)) (Set.Icc P (2*P)) := by
    apply Complex.continuous_ofReal.comp_continuousOn
    exact Real.continuousOn_log.mono (fun x hx => (hp.trans_le hx.1).ne')
  have hg : ContinuousOn (logPhaseDeriv m β) (Set.Icc P (2*P)) := by
    unfold logPhaseDeriv
    apply (hdContinuous.continuousOn.div hlContinuous hne).sub
    apply ContinuousOn.div _ (hlContinuous.pow 2) (fun x hx => pow_ne_zero _ (hne x hx))
    apply hoContinuous.continuousOn.mul
    exact Complex.continuous_ofReal.continuousOn.inv₀ (fun x hx => by exact_mod_cast (hp.trans_le hx.1).ne')
  have hf (x : ℝ) (hx : x ∈ Set.Icc P (2*P)) : ‖logPhase m β x‖ ≤ 1 := by
    rw [logPhase,norm_div,norm_oscillation,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg ((by norm_num : (0:ℝ) ≤ 1).trans (hlog x hx))]
    exact (div_le_one (zero_lt_one.trans_le (hlog x hx))).mpr (hlog x hx)
  have hK (x : ℝ) (hx : x ∈ Set.Icc P (2*P)) : ‖logPhaseDeriv m β x‖ ≤ C + P⁻¹ := by
    have hx0 := hp.trans_le hx.1
    have hlog' := hlog x hx
    have hlog0 := zero_lt_one.trans_le hlog'
    apply (norm_sub_le _ _).trans
    simp only [oscillationDeriv,norm_div,norm_mul,norm_pow,norm_inv,norm_oscillation,
      Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,abs_of_pos hx0,
      abs_of_pos hlog0,mul_one,one_mul,show ‖(2 : ℂ)‖ = 2 by norm_num]
    have hm : ‖(m+1 : ℂ)‖ = (m+1 : ℝ) := by
      rw [← Nat.cast_add_one,Complex.norm_natCast]; push_cast; rfl
    rw [hm]
    apply add_le_add
    · apply (div_le_self (by positivity) hlog').trans
      dsimp [C]
      gcongr
      exact hx.2
    · exact (div_le_self (by positivity) (one_le_pow₀ hlog')).trans
        (inv_anti₀ hp hx.1)
  have h := dyadic_abel_error hp.le (show P ≤ 2*P by linarith) w d (logPhase m β)
    (logPhaseDeriv m β) (fun x hx => logPhase_deriv m β (hP.trans_le hx.1)) hg hf hK herr
  convert h using 1
  dsimp [C]
  field_simp
  ring

end
end KawadaWooley
