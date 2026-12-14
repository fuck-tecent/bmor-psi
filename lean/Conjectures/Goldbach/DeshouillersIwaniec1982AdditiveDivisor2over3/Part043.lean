import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part042
import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part037

section
namespace DiAdditiveResearch.Signed
open MeasureTheory Set Complex BlueMod.FI BlueMod.CRK
open Erdos287 Erdos287.KuznetsovRadial Erdos287.MaassPoincare Erdos287.SpectralResolution
  Erdos287.SpectralProbe Erdos287.BesselTransform
noncomputable section

set_option maxHeartbeats 600000 in
/-- The two high-frequency decay estimates apply to the very same multiplier
used by the spectral sieve. -/
theorem multiplier_real_frequency {τ r : ℝ} (hτ : 0 < τ) (hsmall : 8*τ < 1/4)
    (hr : 1/4 ≤ r) (hy : 1 ≤ 2*tpar r) (g : WinTest τ (8*τ))
    (v : ℝ) (w w' w'' : ℝ → ℂ) {W : ℝ} (hwg : w = fun t => g.physical (τ*t)/(t:ℂ))
    (hw : ∀ t ∈ Icc (1:ℝ) 8, HasDerivAt w (w' t) t)
    (hw' : ∀ t ∈ Icc (1:ℝ) 8, HasDerivAt w' (w'' t) t) (hc : ContinuousOn w'' (Icc (1:ℝ) 8))
    (hW : ∀ t ∈ Icc (1:ℝ) 8, ‖w t‖ ≤ W ∧ ‖w' t‖ ≤ W ∧ ‖w'' t‖ ≤ W)
    (ha : w 1 = 0 ∧ w' 1 = 0) (hb : w 8 = 0 ∧ w' 8 = 0) :
    let y := 2*tpar r
    let z := v*τ
    let M := ‖multOpp (modulateWindow g v).physical r‖
    let C := 2*Real.sqrt (4*Real.pi*Real.exp (-(Real.pi*y))/y)*Real.exp (8*‖(((4*τ:ℝ):ℂ)^2)‖)
    M ≤ C*(7168*W/Real.sqrt y) ∧
      ((2*y ≤ |z| ∨ 16*|z| ≤ y) → M ≤ C*(291312*W/(|z|+y)^2)) := by
  have he : 2*spectralOrder r = ((2*tpar r:ℝ):ℂ)*Complex.I := by
    rw [KuzOpp.spectralOrder_eq]
    have h0 : thpar r = 0 := Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr hr)
    rw [h0]; push_cast; ring
  have h := physical_K_decay hτ hsmall hy (v*τ) w w' w'' hw hw' hc hW ha hb
  subst w
  dsimp only at h ⊢
  rw [multiplier_normalized hτ,he,norm_mul,Complex.norm_ofNat]
  constructor
  · exact (mul_le_mul_of_nonneg_left h.1 (by norm_num : 0 ≤ (2:ℝ))).trans_eq (by ring)
  · intro hsep
    exact (mul_le_mul_of_nonneg_left (h.2 hsep) (by norm_num : 0 ≤ (2:ℝ))).trans_eq (by ring)

set_option maxHeartbeats 600000 in
/-- For the complementary, zero, and bounded principal orders the modulation
alone supplies arbitrarily many powers, including the lower Selberg endpoint. -/
theorem multiplier_small_argument {τ r : ℝ} (hτ : 0 < τ) (hsmall : τ ≤ 1/100)
    (hr : 3/16 ≤ r) (g : WinTest τ (8*τ)) (v : ℝ) (hv : v ≠ 0) (N : ℕ)
    (w : ℕ → ℝ → ℂ) {W : ℝ} (hwg : w 0 = fun t => g.physical (τ*t)/(t:ℂ))
    (hw0 : Continuous (w 0)) (hw : ∀ j < N, ∀ t ∈ Icc (1:ℝ) 8, HasDerivAt (w j) (w (j+1) t) t)
    (hc : ∀ j ≤ N, ContinuousOn (w j) (Icc (1:ℝ) 8))
    (hzero : ∀ j < N, w j 1 = 0 ∧ w j 8 = 0) (hW : ∀ t ∈ Icc (1:ℝ) 8, ‖w N t‖ ≤ W) :
    ‖multOpp (modulateWindow g v).physical r‖ ≤
      (14*W/|v*τ|^N)*((Real.log (2/τ)+2)*(2/τ)^|2*thpar r|) := by
  have he : (2*spectralOrder r).re = 2*thpar r := by rw [KuzOpp.spectralOrder_eq]; norm_num
  have ht : 0 ≤ thpar r := Real.sqrt_nonneg _
  have ht' : thpar r ≤ 1/4 := by
    unfold thpar
    apply Real.sqrt_le_iff.mpr
    constructor <;> linarith
  have hb : |(2*spectralOrder r).re| ≤ 1/2 := by rw [he,abs_of_nonneg (by positivity)]; linarith
  have h := oscillatory_K_small_argument (a:=1) (b:=8) (by norm_num) (by norm_num) hτ
    (by simpa using hsmall) (mul_ne_zero hv hτ.ne') N w hw0 hw hc hzero hW (2*spectralOrder r) hb
  rw [he] at h
  simp only [mul_one,hwg] at h
  rw [multiplier_normalized hτ,norm_mul,Complex.norm_ofNat]
  exact (mul_le_mul_of_nonneg_left h (by norm_num : 0 ≤ (2:ℝ))).trans_eq (by ring)
end
end DiAdditiveResearch.Signed
end

section
namespace DiAdditiveResearch.Signed
open MeasureTheory Set Complex BlueMod.FI BlueMod.CRK
open Erdos287 Erdos287.KuznetsovRadial Erdos287.SpectralProbe Erdos287.BesselTransform
noncomputable section

def smallWindowLogTest {τ : ℝ} (hτ : 0 < τ) (hcut : 8*τ ≤ 1/100)
    (g : WinTest τ (8*τ)) : LogTest τ⁻¹ where
  profile := g.profile
  smooth := g.smooth
  compact := g.compact
  window u hu := by
    obtain ⟨h1,h2⟩ := g.window u hu
    have h3 : 1 ≤ τ⁻¹*Real.exp u := by
      rw [← div_eq_inv_mul,le_div_iff₀ hτ]; simpa using h1
    have h4 : τ⁻¹*Real.exp u ≤ 8 := by
      rw [← div_eq_inv_mul,div_le_iff₀ hτ]; exact h2
    refine ⟨(Real.exp_le_one_iff.mpr (by norm_num)).trans h3, h4.trans ?_,h2.trans hcut⟩
    linarith [Real.add_one_le_exp (10:ℝ)]

/-- The six-derivative logarithmic test estimate normalized with the same
cosh as in the spectral sieve, at all high real frequencies. -/
theorem multiplier_six_derivatives {τ r : ℝ} (hτ : 0 < τ) (hcut : 8*τ ≤ 1/100)
    (hr : 1/4 ≤ r) (ht : 1 ≤ tpar r) (g : WinTest τ (8*τ)) :
    Real.cosh (Real.pi*tpar r)*‖multOpp g.physical r‖*(tpar r)^4 ≤
      (Real.pi/2)*Real.exp 200*(1+Real.log (2*τ⁻¹))*derivativeBudget (smallWindowLogTest hτ hcut g) := by
  let q : C(Unit,ℝ) := ContinuousMap.const Unit r
  have hc := BlueMod.SearsW.SpectralProbe.logTest_physical_continuous g hτ
  have hw := fun P (hP : g.physical P ≠ 0) => BlueMod.SearsW.SpectralProbe.logTest_physical_support g hτ hP
  have he := diTestProfile_regular_eq q hc hτ hw () hr
  rw [KuzOpp.diTestProfile_eq_multOpp q hc hτ hw] at he
  change multOpp g.physical r = (Real.pi / (2 * Real.cosh (Real.pi * tpar r))) • oppositeSignTransform g.physical (tpar r) at he
  let l := smallWindowLogTest hτ hcut g
  have hY : 1 ≤ τ⁻¹ := by rw [← one_div,le_div_iff₀ hτ]; linarith
  have htn : 0 ≤ tpar r := Real.sqrt_nonneg _
  have hh := oppositeSignTransform_largeFrequency_upper l hY (t:=tpar r) (by simpa [abs_of_nonneg htn])
  change ‖oppositeSignTransform g.physical (tpar r)‖ ≤ _ at hh
  rw [abs_of_nonneg htn] at hh
  have hcos := Real.cosh_pos (Real.pi*tpar r)
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have heq : Real.cosh (Real.pi*tpar r)*(Real.pi/(2*Real.cosh (Real.pi*tpar r))*‖oppositeSignTransform g.physical (tpar r)‖) =
      (Real.pi/2)*‖oppositeSignTransform g.physical (tpar r)‖ := by field_simp [hcos.ne']
  rw [heq]
  have hpow : (tpar r)^4 ≤ (1+tpar r)^4 := by gcongr; linarith
  have hnum := (le_div_iff₀ (by positivity)).mp hh
  calc _ = (Real.pi/2)*(‖oppositeSignTransform g.physical (tpar r)‖*(tpar r)^4) := by ring
       _ ≤ (Real.pi/2)*(‖oppositeSignTransform g.physical (tpar r)‖*(1+tpar r)^4) := by gcongr
       _ ≤ (Real.pi/2)*_ := mul_le_mul_of_nonneg_left hnum (by positivity)
       _ = _ := by ring
end
end DiAdditiveResearch.Signed
end

section
namespace DiAdditiveResearch
open BlueMod.FI
noncomputable section

/-- The t^(-5/2) Gamma/IBP estimate and the y^6*t^(-4) six-derivative
estimate yield exactly the cubic tail used by the dyadic spectral large sieve. -/
theorem cubic_spectral_tail {t y A V : ℝ} (ht : 0 < t) (hy : 0 < y)
    (hA : 0 ≤ A) (hV : 0 ≤ V) (hnear : V^2*t^5 ≤ A^2)
    (hfar : V*t^4 ≤ A*y^6) : V*t^3 ≤ A*y^2 := by
  rcases le_total t (y^4) with ht1 | ht2
  · apply (sq_le_sq₀ (by positivity : 0 ≤ V*t^3) (by positivity)).mp
    have h1 := mul_le_mul_of_nonneg_right hnear ht.le
    have h2 := mul_le_mul_of_nonneg_left ht1 (sq_nonneg A)
    nlinarith only [h1,h2]
  · by_contra! hbad
    have h1 := mul_pos (sub_pos.mpr hbad) ht
    have h2 := mul_le_mul_of_nonneg_left ht2 (mul_nonneg hA (sq_nonneg y))
    nlinarith only [h1,h2,hfar]

theorem uniform_cubic_envelope {t y A V : ℝ} (ht : 0 ≤ t) (hy : 0 < y)
    (hA : 0 ≤ A) (hV : 0 ≤ V)
    (hcentral : t ≤ y → V*y ≤ A)
    (hnear : y < t → V^2*t^5 ≤ A^2)
    (hfar : y < t → V*t^4 ≤ A*y^6) :
    V ≤ (A/y)*wdec y t := by
  by_cases hc : t ≤ y
  · simpa only [wdec,max_eq_left hc,div_self hy.ne',one_pow,mul_one]
      using (le_div_iff₀ hy).2 (hcentral hc)
  · have hyt := lt_of_not_ge hc
    have ht0 := hy.trans hyt
    have bound := cubic_spectral_tail ht0 hy hA hV (hnear hyt) (hfar hyt)
    rw [wdec,max_eq_right hyt.le,div_pow]
    calc V ≤ A*y^2/t^3 := (le_div_iff₀ (pow_pos ht0 3)).2 bound
         _ = (A/y)*(y^3/t^3) := by field_simp [hy.ne',ht0.ne'] <;> ring

end
end DiAdditiveResearch
end
