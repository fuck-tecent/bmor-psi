import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.GoodModeCut
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.ModeFrequencyScale

namespace RivatSargos2001
open Finset
noncomputable section

/-- The slope determined by a pair of dyadic Fourier indices stays bounded
    above and below even when the exact ratio is rounded to a rational. -/
theorem rs_approx_slope_range {γ H h k m : ℝ} (hγ : 1/2 ≤ γ) (hH : 0 < H)
    (hh : H ≤ h) (hh' : h ≤ 2*H) (hk : H ≤ k) (hk' : k ≤ 2*H)
    (he : |m-(h/k)^(1/γ)| ≤ 1/8) : 1/8 ≤ m ∧ m ≤ 5 := by
  have hg : 0 < γ := by linarith
  have hk0 := hH.trans_le hk
  have he0 : 0 ≤ 1/γ := by positivity
  have he2 : 1/γ ≤ 2 := (div_le_iff₀ hg).mpr (by linarith)
  have hratlo : (1:ℝ)/2 ≤ h/k := (le_div_iff₀ hk0).mpr (by linarith)
  have hrathi : h/k ≤ 2 := (div_le_iff₀ hk0).mpr (by linarith)
  have ha := Real.rpow_le_rpow (by norm_num : 0 ≤ (1:ℝ)/2) hratlo he0
  have hb := Real.rpow_le_rpow (div_nonneg (hH.le.trans hh) hk0.le) hrathi he0
  have h₁ : (1:ℝ)/4 ≤ ((1:ℝ)/2)^(1/γ) := calc
    _ = ((1:ℝ)/2)^(2:ℝ) := by norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) he2
  have h₂ : (2:ℝ)^(1/γ) ≤ 4 := calc
    _ ≤ (2:ℝ)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) he2
    _ = _ := by norm_num
  constructor <;> linarith only [(abs_le.mp he).1,(abs_le.mp he).2,ha,hb,h₁,h₂]

/-- The normalized base on every intercept in the physical height band
    is comparable to the same gap scale U=δHN^γ. -/
theorem rs_row_amplitude_bounds {γ H k m N δ r : ℝ} (hg : 0 < γ) (hg1 : γ < 1)
    (hH : 0 < H) (hk : H ≤ k) (hk' : k ≤ 2*H) (hN : 0 < N) (hδ : 0 < δ)
    (hm : 1/8 ≤ m) (hm' : m ≤ 5) (hr : δ*N/4 ≤ r) (hr' : r ≤ 33*δ*N) :
    let U := δ*H*N^γ
    U/20 ≤ rowAmplitude γ k m N r ∧ rowAmplitude γ k m N r ≤ 528*U := by
  intro U
  have hm0 : 0 < m := by linarith
  have hη : γ-1 ≤ 0 := by linarith
  have hl : (1:ℝ)/5 ≤ m^(γ-1) := calc
    _ = (5:ℝ)^(-(1:ℝ)) := by norm_num
    _ ≤ (5:ℝ)^(γ-1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ ≤ _ := Real.rpow_le_rpow_of_nonpos hm0 hm' hη
  have hu : m^(γ-1) ≤ 8 := calc
    _ ≤ ((1:ℝ)/8)^(γ-1) := Real.rpow_le_rpow_of_nonpos (by norm_num) hm hη
    _ ≤ ((1:ℝ)/8)^(-(1:ℝ)) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
    _ = _ := by norm_num
  have id : rowAmplitude γ k m N r=k*m^(γ-1)*N^γ*(r/N) := by
    unfold rowAmplitude
    rw [Real.mul_rpow hm0.le hN.le,Real.rpow_sub_one hm0.ne']
    ring
  have hrlo : δ/4 ≤ r/N := (le_div_iff₀ hN).mpr (by linarith only [hr])
  have hrhi : r/N ≤ 33*δ := (div_le_iff₀ hN).mpr hr'
  have hNp := Real.rpow_pos_of_pos hN γ
  have hhigh := mul_le_mul (mul_le_mul hk' hu (Real.rpow_nonneg hm0.le _) (by positivity)) hrhi
    (show 0 ≤ r/N by linarith [hrlo]) (by positivity : 0 ≤ 2*H*8)
  have hlow := mul_le_mul (mul_le_mul hk hl (by norm_num) (hH.le.trans hk)) hrlo
    (by positivity : 0 ≤ δ/4) (mul_nonneg (hH.le.trans hk) (Real.rpow_nonneg hm0.le _))
  rw [id]
  dsimp only [U]
  constructor <;> nlinarith only [mul_le_mul_of_nonneg_right hlow hNp.le,mul_le_mul_of_nonneg_right hhigh hNp.le]

def rsLambdaConstant (γ ζ η : ℝ) :=
  ((1-γ)*γ^(γ/(1-γ)))*γ^(1-γ)⁻¹*ζ^(-γ/(1-γ))*η^(1-γ)⁻¹

/-- The fifth derivative scale on a genuine dual mode retains the Fourier
    height. Both comparison constants depend only on the fixed exponent. -/
theorem rs_row_lambda_bounds {γ u U M N δ H k m r b lo hi : ℝ} {ν : ℤ}
    (hg : 0 < γ) (hg1 : γ < 1) (hU : U=δ*H*N^γ) (hδ : 0 < δ) (hH : 0 < H)
    (hM : 0 < M) (hN : 0 < N) (hb : 0 < b) (hu : U ≤ u) (hu' : u ≤ 2*U)
    (hl : M ≤ lo) (hh : hi ≤ 2*M) (hlh : lo ≤ hi) (hn : ν ∈ stationaryModes γ u lo hi)
    (hk : H ≤ k) (hk' : k ≤ 2*H) (hm : 1/8 ≤ m) (hm' : m ≤ 5)
    (hr : δ*N/4 ≤ r) (hr' : r ≤ 33*δ*N) :
    let K := (b/N)^5*(δ*H*(M*N)^γ)
    rsLambdaConstant γ 2 (1/20)*K ≤ rsRowLambda γ (rsModeCoefficient γ ν) k m N b r ∧
      rsRowLambda γ (rsModeCoefficient γ ν) k m N b r ≤ rsLambdaConstant γ (γ/2) 528*K := by
  intro K
  have hU0 : 0 < U := by rw [hU]; positivity
  let F := U*M^(γ-1)
  let V := rowAmplitude γ k m N r
  let η := V/U
  let ζ := -(ν:ℝ)/F
  have hF : 0 < F := mul_pos hU0 (Real.rpow_pos_of_pos hM _)
  obtain ⟨hnl,hnh⟩ := rs_stationary_frequency_range hg hg1 hU0 hM hu hu' hl hh hlh hn
  obtain ⟨hvl,hvh⟩ := rs_row_amplitude_bounds hg hg1 hH hk hk' hN hδ hm hm' hr hr'
  have hlη : (1:ℝ)/20 ≤ η := (le_div_iff₀ hU0).mpr (by rw [hU]; linarith only [hvl])
  have huη : η ≤ 528 := (div_le_iff₀ hU0).mpr (by rw [hU]; exact hvh)
  have hlζ : γ/2 ≤ ζ := (le_div_iff₀ hF).mpr (by change γ*F/2 ≤ _ at hnl; linarith only [hnl])
  have huζ : ζ ≤ 2 := (div_le_iff₀ hF).mpr hnh
  have hη : 0 < η := (by norm_num : (0:ℝ)<1/20).trans_le hlη
  have hζ : 0 < ζ := (half_pos hg).trans_le hlζ
  have hνr : (ν:ℝ)<0 := by change γ*F/2 ≤ -(ν:ℝ) at hnl; nlinarith only [hnl,mul_pos hg hF]
  have hA := rs_mode_coefficient_positive hg hg1 (by exact_mod_cast hνr : ν<0)
  have hK : 0 < K := by dsimp only [K]; positivity
  have h1 : V=η*(δ*H*N^γ) := by rw [← hU]; dsimp only [η]; field_simp
  have h2 : -(ν:ℝ)=ζ*((δ*H*N^γ)*M^(γ-1)) := by rw [← hU]; change -(ν:ℝ)=(-(ν:ℝ)/F)*F; field_simp
  have hid := originalRowPhase_dual_amplitude hg1 hδ hH hN hM hη hζ h1 h2
  have hfull : rsRowLambda γ (rsModeCoefficient γ ν) k m N b r=rsLambdaConstant γ ζ η*K := by
    unfold rsRowLambda
    rw [abs_of_pos hA]
    dsimp only [rsModeCoefficient,rsLambdaConstant,K]
    have he := congrArg (fun y : ℝ => ((b/N)^5*((1-γ)*γ^(γ/(1-γ)))*γ^(1-γ)⁻¹)*y) hid
    dsimp only [V] at he
    convert he using 1 <;> ring
  rw [hfull]
  have hneg : -γ/(1-γ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hg.le) (sub_pos.mpr hg1).le
  have hpos : 0 ≤ (1-γ)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hg1).le
  have hζl := Real.rpow_le_rpow_of_nonpos hζ huζ hneg
  have hζh := Real.rpow_le_rpow_of_nonpos (half_pos hg) hlζ hneg
  have hηl := Real.rpow_le_rpow (by norm_num : 0 ≤ (1:ℝ)/20) hlη hpos
  have hηh := Real.rpow_le_rpow hη.le huη hpos
  have hpre : 0 ≤ (1-γ)*γ^(γ/(1-γ))*γ^(1-γ)⁻¹ := by positivity
  dsimp only [rsLambdaConstant]
  constructor <;> gcongr

end
end RivatSargos2001

