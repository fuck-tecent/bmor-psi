import Conjectures.Goldbach.Anon07Local.Minor333A

noncomputable section
open Finset Filter Real MeasureTheory AllScalesEPSElliott
open scoped Classical SchwartzMap FourierTransform ComplexConjugate
namespace Sq333

namespace MinorCorr

def width (X : ℕ) := ⌈(U X)^60⌉₊

theorem bigU : Tendsto U atTop atTop :=
  tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem ceil_upper {z : ℝ} (h : 1 ≤ z) : (⌈z⌉₊ : ℝ) ≤ z*2 := by
  have hh := Nat.ceil_lt_add_one (show 0 ≤ z by linarith)
  linarith

theorem width_bounds {X : ℕ} (hu : 2 ≤ U X) :
    0 < width X ∧ (U X)^60 ≤ (width X:ℝ) ∧ (width X:ℝ) ≤ (U X)^61 := by
  have hp : 0 < U X := by linarith
  have hh : 1 ≤ (U X)^60 := one_le_pow₀ (by linarith : 1 ≤ U X)
  have hc : ((U X)^60 : ℝ) ≤ (width X:ℝ) := Nat.le_ceil _
  refine ⟨Nat.cast_pos (α:=ℝ) |>.mp (by linarith),hc,?_⟩
  rw [pow_succ (U X) 60]
  exact (ceil_upper hh).trans (mul_le_mul_of_nonneg_left hu (by positivity))

theorem poly_bound {D c : ℝ} (hD : 0 < D) (hc : 0 < c) :
    ∀ᶠ X : ℕ in atTop, (U X)^D ≤ exp (c * (U X)^(1/16:ℝ)) := by
  have ho : (fun u : ℝ => log u) =o[atTop] (fun u => u^(1/16:ℝ)) := by
    simpa using isLittleO_log_rpow_rpow_atTop 1 (show (0:ℝ) < 1/16 by norm_num)
  filter_upwards [bigU.eventually (ho.bound (c:=c/D) (by positivity)),
    bigU.eventually_ge_atTop 1] with X h hX
  change ‖log (U X)‖ ≤ c/D * ‖(U X)^(1/16:ℝ)‖ at h
  have hu : 0 < U X := by linarith
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (log_nonneg hX),
    abs_of_nonneg (by positivity),div_mul_eq_mul_div,le_div_iff₀ hD] at h
  rw [Real.rpow_def_of_pos hu]
  exact exp_le_exp.mpr h

theorem log_cap {D A : ℝ} (hD : 0 < D) (hA : 0 < A) :
    ∀ᶠ X : ℕ in atTop, (U X)^D ≤ (log X)^(1/A : ℝ) := by
  filter_upwards [poly_bound hD (show (0:ℝ)<1/A by positivity),
    bigU.eventually_ge_atTop 1, eventually_ge_atTop 2] with X h hu hx
  have hl : 0 < log X := log_pos (by exact_mod_cast (show 1 < X from hx))
  refine h.trans ?_
  rw [Real.rpow_def_of_pos hl,exp_le_exp]
  rw [mul_comm (log (log X))]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le hu (by norm_num)) (by positivity)

theorem dist_lower :
    ∀ᶠ X : ℕ in atTop, ∀ a : ℝ, 1/R X ≤ |a| → |a| ≤ 1/2 →
      (U X)^(1/16:ℝ) / 16 ≤ elliottMStar (P a) X := by
  have hθ := Community.modFiveThetaInput_of_community Conjectures.Erdos.EpsModFiveTheta
  have hV := Community.colemanVKPrimeSumInput_of_community Conjectures.Erdos.EpsColemanVkPrimeSum
  have hd := MinorPhase.elliott_high_frequency_distance proved_mertens_input hV
    (classical_pnt_prime_sum_of_mod_five hθ)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hd,bigU.eventually_ge_atTop 0]
    with X h hu a ha ha'
  have h1 : (U X)^(-(15/32):ℝ) ≤ |a| := by rw [Real.rpow_neg hu, ← one_div]; exact ha
  exact (div_le_div_of_nonneg_right (le_max_right _ _) (by norm_num)).trans
    (h 0 a (P a) hu h1 ha' (fun _ _ => (norm_additiveChar _ _).le)
      (fun _ hp _ => primeCountVal_phase_prime .total a hp))

theorem scale_lower {D A : ℝ} (hD : 0 < D) (hA : 0 < A) :
    ∀ᶠ X : ℕ in atTop, ∀ a : ℝ, 1/R X ≤ |a| → |a| ≤ 1/2 →
      (U X)^D ≤ elliottScaleL A (1/40) (P a) X := by
  filter_upwards [dist_lower,log_cap hD hA,
    poly_bound hD (show (0:ℝ)<1/640 by norm_num)] with X hd hl hp a ha ha'
  exact le_min hl (hp.trans (exp_le_exp.mpr (by linarith only [hd a ha ha'])))

theorem phase_conj (a : ℝ) : IsOneBoundedMultiplicative (fun n => conj (P a n)) := by
  have h : IsOneBoundedMultiplicative (P a) := primeCountVal_phase_mult .total a
  refine ⟨by dsimp only; rw [h.1,map_one],fun n hn => ?_,fun m n hm hn hmn => ?_⟩
  · rw [Complex.norm_conj]; exact h.2.1 n hn
  · dsimp only; rw [h.2.2 m n hm hn hmn,map_mul]

theorem corr :
    ∀ᶠ X : ℕ in atTop, ∀ a : ℝ, 1/R X ≤ |a| → |a| ≤ 1/2 →
    ∀ h : ℕ, 1 ≤ h → h ≤ width X →
      ‖∑ n ∈ Icc 1 X, P a n * conj (P a (n+h))‖ ≤ (X:ℝ) / width X := by
  obtain ⟨A,hA,r,hr,C,hC,_,rate⟩ := stage2_unnormalized_rate
    (Community.modFiveThetaInput_of_community Conjectures.Erdos.EpsModFiveTheta)
    (Community.mrtShortExponentialInput_of_community Conjectures.Erdos.EpsMrtShortExponential)
    (Community.oai007Input_of_wordwiseTrace Conjectures.Erdos.EpsOai007WordwiseTrace)
  have hAp : 0 < A := by linarith
  filter_upwards [scale_lower (show (0:ℝ)<6100 by norm_num) hAp,
    scale_lower (show (0:ℝ)<62/r by positivity) hAp,bigU.eventually_ge_atTop 2,
    bigU.eventually_ge_atTop C, eventually_ge_atTop 3] with X h1 h2 hu hC' hx a ha ha' h hh hh'
  obtain ⟨hw,_,hw'⟩ := width_bounds hu
  let L := elliottScaleL A (1/40) (P a) X
  have hup : 0 < U X := by linarith
  have hlp : 0 < L := lt_of_lt_of_le (by positivity : (0:ℝ) < U X ^ (6100:ℝ)) (h1 a ha ha')
  have hhL : (h:ℝ) ≤ L^(1/100:ℝ) := by
    refine ((Nat.cast_le.mpr hh').trans hw').trans ?_
    have ht := Real.rpow_le_rpow (by positivity) (h1 a ha ha') (show (0:ℝ) ≤ 1/100 by norm_num)
    rw [← Real.rpow_mul hup.le, show (6100:ℝ)*(1/100) = (61:ℕ) by norm_num, Real.rpow_natCast] at ht
    exact ht
  have hwL : C * (width X:ℝ) ≤ L^r := by
    have ht := Real.rpow_le_rpow (by positivity) (h2 a ha ha') hr.le
    rw [← Real.rpow_mul hup.le, div_mul_cancel₀ _ hr.ne', show (62:ℝ) = (62:ℕ) by norm_num,
      Real.rpow_natCast] at ht
    rw [pow_succ' (U X) 61] at ht
    exact (mul_le_mul hC' hw' (by positivity) hup.le).trans ht
  have hx' : (3:ℝ) ≤ X := by exact_mod_cast hx
  have hxp : (0:ℝ) < X := by linarith
  have hc := rate X hx' (P a) _ (primeCountVal_phase_mult .total a) (phase_conj a)
    h 1 0 hh hhL le_rfl
  have he : elliottProgressionSum (P a) (fun n => conj (P a n)) X h 1 0 =
      ∑ n ∈ Icc 1 X, P a n * conj (P a (n+h)) := by
    simp [elliottProgressionSum,Int.modEq_one]
  rw [he, one_div, ← div_eq_inv_mul] at hc
  have hb : C * L^(-r) ≤ 1 / (width X:ℝ) := by
    rw [Real.rpow_neg hlp.le,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact hwL
  have hhx := (div_le_iff₀ hxp).mp (hc.trans hb)
  rwa [div_mul_eq_mul_div,one_mul] at hhx

end MinorCorr
end Sq333
end
