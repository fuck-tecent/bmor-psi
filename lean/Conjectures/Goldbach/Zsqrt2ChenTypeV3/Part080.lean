import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part066
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part064
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part024
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part033
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part065
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part067
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

section
namespace RootTwoDot.HinzMitsuiCenteredFejer
open Complex MeasureTheory AddCircle Set HinzFejerKernel HinzFejerArcTaper
open scoped Classical BigOperators NNReal
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1800000 in
theorem centered_approx_bound {ι : Type*} (S : Finset ι) (w : ι→ℂ)
    (p : ι→HinzFejerKernel.T) {N : ℕ} (hN : 0<N)
    (f : C(HinzFejerKernel.T,ℂ)) (H : ℂ) {R E : ℝ} (hR : 0≤R) (_hE : 0≤E)
    (hf : ∀ z,‖f z‖≤R)
    (hm : ∀ m : ℤ, |m|<(N:ℤ) →
      ‖(∑ i∈S,w i*fourier m (p i))-(if m=0 then H else 0)‖≤E) :
    ‖(∑ i∈S,w i*approx N f (p i))-H*(∫ z:HinzFejerKernel.T,f z ∂haarAddCircle)‖
       ≤ (N:ℝ)*R*E := by
  let A (j k : ℕ) := ∫ z:HinzFejerKernel.T,fourier ((k:ℤ)-(j:ℤ)) z*f z ∂haarAddCircle
  let U := ∫ z:HinzFejerKernel.T,f z ∂haarAddCircle
  let W (m : ℤ) := ∑ i∈S,w i*fourier m (p i)
  let F (j k : ℕ) := A j k*W ((j:ℤ)-(k:ℤ))
  let D (j k : ℕ) := A j k*(if (j:ℤ)-(k:ℤ)=0 then H else 0)
  have hF : (∑ i∈S,w i*approx N f (p i)) =
      (∑ j∈Finset.range N,∑ k∈Finset.range N,F j k)/(N:ℂ) := by
    simp_rw [approx_modes hN,←mul_div_assoc,Finset.mul_sum,←Finset.sum_div]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _=>?_ )
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _=>?_ )
    unfold F W A
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _=>by ring)
  have hD (j : ℕ) (hj : j∈Finset.range N) : (∑ k∈Finset.range N,D j k)=U*H := by
    rw [Finset.sum_eq_single j]
    · simp [D,A,U,fourier_apply]
    · intro k _ hkj
      have hk : (j:ℤ)-(k:ℤ)≠0 := sub_ne_zero.mpr (by exact_mod_cast hkj.symm)
      simp [D,hk]
    · exact fun h=>False.elim (h hj)
  have hD' : (∑ j∈Finset.range N,∑ k∈Finset.range N,D j k)=(N:ℂ)*(H*U) := by
    rw [Finset.sum_congr rfl hD]
    simp [nsmul_eq_mul,mul_comm]
  have hN₀ : (N:ℂ)≠0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have he : (∑ i∈S,w i*approx N f (p i))-H*U =
      (∑ j∈Finset.range N,∑ k∈Finset.range N,(F j k-D j k))/(N:ℂ) := by
    simp_rw [Finset.sum_sub_distrib]
    rw [hF,hD',sub_div]
    field_simp
  change ‖(∑ i∈S,w i*approx N f (p i))-H*U‖≤_
  rw [he,norm_div,Complex.norm_natCast]
  apply (div_le_iff₀ (Nat.cast_pos.mpr hN : (0:ℝ)<N)).mpr
  have hterm (j : ℕ) (hj : j∈Finset.range N) (k : ℕ) (hk : k∈Finset.range N) :
      ‖F j k-D j k‖≤R*E := by
    have hj' : (j:ℤ)<N := by exact_mod_cast Finset.mem_range.mp hj
    have hk' : (k:ℤ)<N := by exact_mod_cast Finset.mem_range.mp hk
    have h : |(j:ℤ)-(k:ℤ)|<(N:ℤ) := abs_lt.mpr
      ⟨by linarith [show (0:ℤ)≤j by positivity],by linarith [show (0:ℤ)≤k by positivity]⟩
    unfold F D
    rw [←mul_sub,norm_mul]
    exact mul_le_mul (mode_integral_norm_le hf _) (hm _ h) (norm_nonneg _) hR
  calc
    _ ≤ ∑ j∈Finset.range N,∑ k∈Finset.range N,‖F j k-D j k‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _=>norm_sum_le _ _))
    _ ≤ ∑ _j∈Finset.range N,∑ _k∈Finset.range N,R*E :=
      Finset.sum_le_sum fun j hj => Finset.sum_le_sum (hterm j hj)
    _ = _ := by simp [nsmul_eq_mul]; ring



set_option maxHeartbeats 1800000 in
theorem centered_taper_bound {ι : Type*} (S : Finset ι) (w : ι→ℂ)
    (p : ι→HinzFejerKernel.T) {N : ℕ} (hN : 0<N)
    (f : C(HinzFejerKernel.T,ℂ)) (H : ℂ) {δ R ε E M : ℝ}
    (hδ : 0<δ) (hR : 0≤R) (hε : 0≤ε) (hE : 0≤E) (hf : ∀ z,‖f z‖≤R)
    (hlocal : ∀ x z,‖fourier 1 z-1‖<δ → ‖f (x-z)-f x‖≤ε)
    (hM : (∑ i∈S,‖w i‖)≤M)
    (hm : ∀ m : ℤ, |m|<(N:ℤ) →
      ‖(∑ i∈S,w i*fourier m (p i))-(if m=0 then H else 0)‖≤E) :
    ‖(∑ i∈S,w i*f (p i))-H*(∫ z:HinzFejerKernel.T,f z ∂haarAddCircle)‖ ≤
      (N:ℝ)*R*E+M*(ε+8*R/((N:ℝ)*δ^2)) := by
  let U := ∫ z:HinzFejerKernel.T,f z ∂haarAddCircle
  let A := ∑ i∈S,w i*approx N f (p i)
  let Δ := ∑ i∈S,w i*(f (p i)-approx N f (p i))
  let B := ε+8*R/((N:ℝ)*δ^2)
  have hsum : (∑ i∈S,w i*f (p i))=A+Δ := by
    unfold A Δ
    rw [←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _=>by ring)
  have hΔ : ‖Δ‖≤M*B := by
    calc
      _ ≤ ∑ i∈S,‖w i*(f (p i)-approx N f (p i))‖ := norm_sum_le _ _
      _ ≤ ∑ i∈S,‖w i‖*B := by
        refine Finset.sum_le_sum (fun i _=>?_ )
        rw [norm_mul,norm_sub_rev]
        exact mul_le_mul_of_nonneg_left (approx_error hN f (p i) hδ hR hε hf (hlocal (p i)))
          (norm_nonneg _)
      _ = (∑ i∈S,‖w i‖)*B := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hM (by unfold B; positivity)
  rw [hsum,add_sub_right_comm]
  exact (norm_add_le _ _).trans (add_le_add
    (centered_approx_bound S w p hN f H hR hE hf hm) hΔ)

end
end RootTwoDot.HinzMitsuiCenteredFejer

end

section
namespace RootTwoDot.HinzPerronBoxCoordinates
open Complex Set Filter AddCircle MeasureTheory
open HinzVaughan HinzDivisorMoment HinzMitsuiModes HinzSwitch HinzAngularPrimeSum
open HinzMitsuiUnweightedSector
open HinzFejerArcTaper HinzMitsuiCenteredFejer
open scoped Classical BigOperators
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2200000 in
theorem principal_annular_modes_exact {r s Y X : ℝ}
    (ht : r+s=2) (hn : r*s= -1) (hr : 1<r) (hY : 0≤Y) (hYX : Y≤X) (m : ℤ) :
    (∑ J∈primeAnnulus Y X,(Real.log (normI J):ℂ)*
      fourier (T:=1) m ((canonicalAngle ht hn hr J:ℝ):AddCircle (1:ℝ))) =
        thetaTwist ht hn hr m X-thetaTwist ht hn hr m Y := by
  have he (J : Ideal GI) (hJ : J∈primeAnnulus Y X) :
      fourier (T:=1) m ((canonicalAngle ht hn hr J:ℝ):AddCircle (1:ℝ))=
        idealMode ht hn hr m J := by
    have hz := ((mem_primeAnnulus hY hYX).1 hJ).1
    rw [canonicalAngle,dite_eq_left hz,idealMode,dite_eq_left hz,fourier_coe_apply,phase]
    simp only [ofReal_one,div_one]
  rw [Finset.sum_congr rfl (fun J hJ=>congrArg ((Real.log (normI J):ℂ)*·) (he J hJ)),
    primeAnnulus,Finset.sum_sdiff_eq_sub (primesLE_mono hY hYX)]
  rfl

set_option maxHeartbeats 2200000 in
theorem thetaTwist_zero_eq {r s x : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r) :
    thetaTwist ht hn hr 0 x=(primeIdealTheta x:ℂ) := by
  rw [thetaTwist,primeIdealTheta,Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun p hp=>?_ )
  have hpP := (Finset.mem_filter.mp hp).2
  rw [HinzGoldenEulerBoundary.mode_zero ht hn hr (show p≠⊥ from hpP.ne_zero),mul_one]

/-- The zero and nonzero integer mode estimates needed on a principal annulus. -/
def PrincipalModeBounds {r s : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r) (D : ℝ) : Prop :=
  (∃ k : ℝ, 0<k ∧ ∀ᶠ x : ℝ in atTop,
    |primeIdealTheta x-x|≤x*Real.exp (-k*Real.sqrt (Real.log x))) ∧
  (∃ k : ℝ, 0<k ∧ ∀ᶠ x : ℝ in atTop,
    ∀ j : ℤ, j≠0 → |(j:ℝ)|≤(Real.log x)^D →
      ‖thetaTwist ht hn hr j x‖≤x*Real.exp (-k*Real.sqrt (Real.log x)))

set_option maxHeartbeats 2200000 in
theorem principal_annular_modes_centered {r s D : ℝ}
    (ht : r+s=2) (hn : r*s= -1) (hr : 1<r) (hD : 0≤D)
    (hModes : PrincipalModeBounds ht hn hr D) :
    ∃ k Y₀ : ℝ, 0<k ∧ 1≤Y₀ ∧ ∀ Y≥Y₀, ∀ X≥Y, ∀ m : ℤ,
      |(m:ℝ)|≤(Real.log Y)^D →
      ‖(∑ J∈primeAnnulus Y X,(Real.log (normI J):ℂ)*
          fourier (T:=1) m ((canonicalAngle ht hn hr J:ℝ):AddCircle (1:ℝ)))-
        (if m=0 then ((X-Y:ℝ):ℂ) else 0)‖ ≤
          2*X*Real.exp (-k*Real.sqrt (Real.log Y)) := by
  obtain ⟨k1,hk1,H1⟩ := hModes.1
  obtain ⟨k2,hk2,H2⟩ := hModes.2
  obtain ⟨Y1,hY1⟩ := eventually_atTop.1 H1
  obtain ⟨Y2,hY2⟩ := eventually_atTop.1 H2
  let k := min k1 k2
  let Y₀ := max 1 (max Y1 Y2)
  have hk : 0<k := lt_min hk1 hk2
  have hY0 : 1≤Y₀ := le_max_left _ _
  refine ⟨k,Y₀,hk,hY0,?_⟩
  intro Y hY X hYX m hm
  have hYp : 1≤Y := hY0.trans hY
  have hXp : 1≤X := hYp.trans hYX
  have hY10 : Y1≤Y := (le_max_left _ _).trans ((le_max_right _ _).trans hY)
  have hY20 : Y2≤Y := (le_max_right _ _).trans ((le_max_right _ _).trans hY)
  have hLY : 0≤Real.log Y := Real.log_nonneg hYp
  have hLX : Real.log Y≤Real.log X := Real.log_le_log (zero_lt_one.trans_le hYp) hYX
  let E := X*Real.exp (-k*Real.sqrt (Real.log Y))
  have hcmp (j z : ℝ) (hj : k≤j) (hz : Y≤z) (hzz : z≤X) :
      z*Real.exp (-j*Real.sqrt (Real.log z))≤E := by
    have hl := Real.sqrt_le_sqrt (Real.log_le_log (zero_lt_one.trans_le hYp) hz)
    have hz0 : 0≤z := zero_le_one.trans (hYp.trans hz)
    have he : -j*Real.sqrt (Real.log z) ≤ -k*Real.sqrt (Real.log Y) := by
      nlinarith only [mul_le_mul_of_nonneg_left hl (hk.le.trans hj),
        mul_le_mul_of_nonneg_right hj (Real.sqrt_nonneg (Real.log Y))]
    exact mul_le_mul hzz (Real.exp_le_exp.mpr he) (Real.exp_pos _).le (zero_le_one.trans hXp)
  rw [principal_annular_modes_exact ht hn hr (zero_le_one.trans hYp) hYX]
  by_cases he : m=0
  · subst m
    rw [ite_eq_left rfl,thetaTwist_zero_eq ht hn hr,thetaTwist_zero_eq ht hn hr,←Complex.ofReal_sub,
      ←Complex.ofReal_sub,Complex.norm_real,show primeIdealTheta X-primeIdealTheta Y-(X-Y)=
        (primeIdealTheta X-X)-(primeIdealTheta Y-Y) by ring]
    have hX := (hY1 X (hY10.trans hYX)).trans (hcmp k1 X (min_le_left _ _) hYX le_rfl)
    have hY' := (hY1 Y hY10).trans (hcmp k1 Y (min_le_left _ _) le_rfl hYX)
    have H := (abs_sub _ _).trans (add_le_add hX hY')
    convert H using 1; unfold E; ring
  · rw [ite_eq_right he,sub_zero]
    have hmx : |(m:ℝ)|≤(Real.log X)^D :=
      hm.trans (Real.rpow_le_rpow hLY hLX hD)
    have hX := (hY2 X (hY20.trans hYX) m he hmx).trans
      (hcmp k2 X (min_le_right _ _) hYX le_rfl)
    have hY' := (hY2 Y hY20 m he hm).trans (hcmp k2 Y (min_le_right _ _) le_rfl hYX)
    have H := (norm_sub_le _ _).trans (add_le_add hX hY')
    convert H using 1; unfold E; ring

end
end RootTwoDot.HinzPerronBoxCoordinates

end

section
namespace RootTwoDot.HinzMitsuiCenteredFejer
open Complex MeasureTheory AddCircle Set HinzFejerKernel HinzFejerArcTaper HinzMitsuiShifted
open scoped Classical BigOperators
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1600000 in
private theorem ico_restrict (a b : ℝ) (ha : 0≤a) (hb : b≤1) :
    (volume.restrict (Ico (0:ℝ) 1)).restrict (Ico a b)=volume.restrict (Ico a b) :=
  Measure.restrict_restrict_of_subset (Ico_subset_Ico ha hb)

set_option maxHeartbeats 1600000 in
private theorem indicator_integral (a b : ℝ) (ha : 0≤a) (hab : a≤b) (hb : b≤1) :
    (∫ x in Ico (0:ℝ) 1,(Ico a b).indicator (fun _=>(1:ℝ)) x)=b-a := by
  rw [integral_indicator measurableSet_Ico,ico_restrict a b ha hb,setIntegral_const,
    smul_eq_mul,mul_one,measureReal_def,Real.volume_Ico,ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

set_option maxHeartbeats 1600000 in
private theorem indicator_integrable (a b : ℝ) (ha : 0≤a) (hb : b≤1) :
    IntegrableOn ((Ico a b).indicator (fun _=>(1:ℝ))) (Ico (0:ℝ) 1) := by
  unfold IntegrableOn
  rw [integrable_indicator_iff measurableSet_Ico,IntegrableOn,ico_restrict a b ha hb]
  exact integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)

set_option maxHeartbeats 1600000 in
private theorem wave_zero' (x : ℝ) : wave 0 x=1 := by simp [wave]

set_option maxHeartbeats 1600000 in
theorem realArc_taper_mean {l u η : ℝ} (hl : 0≤l) (hlu : l≤u) (hu : u≤1) (hη : 0<η) :
    ‖(∫ z:HinzFejerKernel.T,taper l u η 0 hl hu hη z ∂haarAddCircle)-(u-l:ℝ)‖≤2*η := by
  let f := taper l u η 0 hl hu hη
  let a := min u (l+η)
  let b := max l (u-η)
  let g := (Ico l u).indicator (fun _=>(1:ℂ))
  let A := (Ico l a).indicator (fun _=>(1:ℝ))
  let B := (Ico b u).indicator (fun _=>(1:ℝ))
  have hA : l≤a := le_min hlu (by linarith)
  have hA1 : a≤1 := (min_le_left _ _).trans hu
  have hB : b≤u := max_le hlu (by linarith)
  have hB0 : 0≤b := hl.trans (le_max_left _ _)
  let lift (x : ℝ) := f (x:HinzFejerKernel.T)
  have hH : (∫ z:HinzFejerKernel.T,f z ∂haarAddCircle)=(∫ x in Ico (0:ℝ) 1,lift x) := by
    rw [integral_haarAddCircle,inv_one,one_smul,integral_Ico_eq_integral_Ioc]
    simpa [lift,zero_add] using (AddCircle.integral_preimage (1:ℝ) 0 f).symm
  have hG : (∫ x in Ico (0:ℝ) 1,g x)= (u-l:ℝ) := by
    unfold g
    rw [integral_indicator measurableSet_Ico,ico_restrict l u hl hu,setIntegral_const,
      measureReal_def,Real.volume_Ico,ENNReal.toReal_ofReal (sub_nonneg.mpr hlu)]
    simp
  have hg : IntegrableOn g (Ico (0:ℝ) 1) := by
    unfold g IntegrableOn
    rw [integrable_indicator_iff measurableSet_Ico,IntegrableOn,ico_restrict l u hl hu]
    exact integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
  have hf : IntegrableOn lift (Ico (0:ℝ) 1) := by
    have hc : Continuous lift := f.continuous.comp (AddCircle.continuous_mk' (1:ℝ))
    exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self
  have hAB : IntegrableOn (fun x=>A x+B x) (Ico (0:ℝ) 1) :=
    (indicator_integrable l a hl hA1).add (indicator_integrable b u hB0 hu)
  change ‖(∫ z:HinzFejerKernel.T,f z ∂haarAddCircle)-(u-l:ℝ)‖≤_
  rw [hH,←hG,←integral_sub hf hg]
  have he (x : ℝ) (hx : x∈Ico (0:ℝ) 1) : ‖lift x-g x‖≤A x+B x := by
    have hs := taper_sharp_point (t:=0) hl hu hη hx
    have hsh : sharpTest l u 0 x=g x := by
      by_cases h : x∈Ico l u <;> simp [sharpTest,g,h,wave_zero']
    rw [hsh,norm_sub_rev] at hs
    have hh : (if x∈Ico l a ∪ Ico b u then (1:ℝ) else 0)≤A x+B x := by
      by_cases ha : x∈Ico l a <;> by_cases hb : x∈Ico b u <;> simp [A,B,ha,hb]
    exact hs.trans hh
  apply (norm_integral_le_of_norm_le hAB (ae_restrict_of_forall_mem measurableSet_Ico he)).trans
  rw [integral_add (indicator_integrable l a hl hA1) (indicator_integrable b u hB0 hu)]
  change (∫ x in Ico (0:ℝ) 1,(Ico l a).indicator (fun _=>(1:ℝ)) x)+
    (∫ x in Ico (0:ℝ) 1,(Ico b u).indicator (fun _=>(1:ℝ)) x)≤_
  rw [indicator_integral l a hl hA hA1,indicator_integral b u hB0 hB hu]
  have h1 : a≤l+η := min_le_right _ _
  have h2 : u-η≤b := le_max_right _ _
  linarith

end
end RootTwoDot.HinzMitsuiCenteredFejer

end

section
namespace RootTwoDot.HinzPerronBoxCoordinates
open Complex Set Filter AddCircle MeasureTheory
open HinzVaughan HinzDivisorMoment HinzMitsuiModes HinzSwitch HinzAngularPrimeSum
open HinzMitsuiUnweightedSector
open HinzFejerArcTaper HinzMitsuiCenteredFejer
open HinzMitsuiShifted
open scoped Classical BigOperators
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩


set_option maxHeartbeats 2200000 in
theorem principal_annular_sharp_arc {r s D : ℝ}
    (ht : r+s=2) (hn : r*s= -1) (hr : 1<r) (hD : 0≤D)
    (hModes : PrincipalModeBounds ht hn hr D) :
    ∃ k Y₀ : ℝ, 0<k ∧ 1≤Y₀ ∧ ∀ Y≥Y₀, ∀ X≥Y,
      ∀ (N : ℕ), 0<N → (N:ℝ)≤(Real.log Y)^D →
      ∀ l u : ℝ, 0≤l → l≤u → u≤1 →
      ∀ η δ : ℝ, 0<η → 0<δ →
      |(∑ J∈primeAnnulus Y X with canonicalAngle ht hn hr J∈Ico l u,Real.log (normI J)) -
        (X-Y)*(u-l)| ≤
       (N:ℝ)*(2*X*Real.exp (-k*Real.sqrt (Real.log Y)))+
        ((idealDensity r s*(X-Y)+68*Real.sqrt X)*Real.log X)*
          ((taperRate η 0/4)*δ+8/((N:ℝ)*δ^2))+
        (2*idealDensity r s*(X-Y)*η+136*Real.sqrt X)*Real.log X+
        (X-Y)*(2*η) := by
  obtain ⟨k,Y₀,hk,hY₀,Hmode⟩ := principal_annular_modes_centered ht hn hr hD hModes
  refine ⟨k,Y₀,hk,hY₀,?_⟩
  intro Y hY X hYX N hN hND l u hl hlu hu η δ hη hδ
  have hY1 := hY₀.trans hY
  have hY0 : 0≤Y := zero_le_one.trans hY1
  have hX1 := hY1.trans hYX
  let S := primeAnnulus Y X
  let w (J : Ideal GI) := ((Real.log (normI J):ℝ):ℂ)
  let p := canonicalAngle ht hn hr
  let f := taper l u η 0 hl hu hη
  let E := 2*X*Real.exp (-k*Real.sqrt (Real.log Y))
  let M := (idealDensity r s*(X-Y)+68*Real.sqrt X)*Real.log X
  let B := (2*idealDensity r s*(X-Y)*η+136*Real.sqrt X)*Real.log X
  let H := X-Y
  have hE : 0≤E := by unfold E; positivity [zero_le_one.trans hX1]
  have hHp : 0≤H := sub_nonneg.mpr hYX
  have hε : 0≤(taperRate η 0/4)*δ := by unfold taperRate; positivity [Real.pi_pos]
  have hp : ∀ J∈S,p J∈Ico 0 1 := fun J hJ=>primeAnnulus_angle ht hn hr hY0 hYX hJ
  have hw : ∀ J : Ideal GI,‖(1:ℂ)‖≤1 := fun _=>by simp
  have hM := prime_arc_log_mass ht hn hr hY1 hYX (l:=0) (u:=1) le_rfl zero_le_one le_rfl hw
  have he : S.filter (fun J=>p J∈Ico 0 1)=S := Finset.filter_eq_self.mpr hp
  change (∑ J∈S with p J∈Ico 0 1,‖w J*(1:ℂ)‖)≤_ at hM
  simp only [he,mul_one,sub_zero] at hM
  have hB := actual_taper_boundary_mass (l:=l) (u:=u) (η:=η) ht hn hr hY1 hYX hl hlu hu hη.le hw
  change (∑ J∈S with p J∈Ico l (min u (l+η)) ∪ Ico (max l (u-η)) u,‖w J*(1:ℂ)‖)≤B at hB
  simp only [mul_one] at hB
  have hmode (m : ℤ) (hm : |m|<(N:ℤ)) :
      ‖(∑ J∈S,w J*fourier (T:=1) m ((p J:ℝ):AddCircle (1:ℝ)))-
          (if m=0 then (H:ℂ) else 0)‖ ≤ E := by
    have hrange : |(m:ℝ)|<(N:ℝ) := by exact_mod_cast hm
    exact Hmode Y hY X hYX m (hrange.le.trans hND)
  have hh := centered_taper_bound S w (fun J=>((p J:ℝ):AddCircle (1:ℝ))) hN f (H:ℂ)
    hδ zero_le_one hε hE (taper_norm_le_one hl hu hη)
    (fun x z hz=>(taper_circle_local hl hu hη x z).trans
      (mul_le_mul_of_nonneg_left hz.le (by unfold taperRate; positivity [Real.pi_pos])))
    (show (∑ J∈S,‖w J‖)≤M by simpa [M] using hM) hmode
  let W := ∫ z:HinzFejerKernel.T,f z ∂haarAddCircle
  let taperSum := ∑ J∈S,w J*f ((p J:ℝ):AddCircle (1:ℝ))
  let sharpSum := ∑ J∈S,w J*sharpTest l u 0 (p J)
  have hs : ‖sharpSum-taperSum‖≤B := by
    unfold sharpSum taperSum
    rw [←Finset.sum_sub_distrib]
    rw [Finset.sum_filter] at hB
    apply (norm_sum_le _ _).trans
    refine (Finset.sum_le_sum (fun J hJ=>?_)).trans hB
    rw [←mul_sub,norm_mul]
    have hd := taper_sharp_point (t:=0) hl hu hη (hp J hJ)
    change ‖sharpTest l u 0 (p J)-f ((p J:ℝ):AddCircle (1:ℝ))‖≤_ at hd
    by_cases h : p J∈Ico l (min u (l+η)) ∪ Ico (max l (u-η)) u
    · simp only [h,ite_eq_left] at hd ⊢
      exact mul_le_of_le_one_right (norm_nonneg _) hd
    · simp only [h] at hd ⊢
      exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hd
  have hM' : ‖(H:ℂ)*W-(H:ℂ)*(u-l:ℝ)‖ ≤ H*(2*η) := by
    rw [←mul_sub,norm_mul,Complex.norm_of_nonneg hHp]
    exact mul_le_mul_of_nonneg_left (realArc_taper_mean hl hlu hu hη) hHp
  have hsharp : sharpSum=(((∑ J∈S with p J∈Ico l u,Real.log (normI J)):ℝ):ℂ) := by
    unfold sharpSum
    rw [Complex.ofReal_sum,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro J hJ
    by_cases hj : p J∈Ico l u <;>
      simp [w,sharpTest,hj,HinzMitsuiShifted.wave]
  have hcenter : ‖taperSum-(H:ℂ)*W‖ ≤
      (N:ℝ)*E+M*((taperRate η 0/4)*δ+8/((N:ℝ)*δ^2)) := by
    simpa [W,taperSum] using hh
  have hf' : ‖sharpSum-(H:ℂ)*(u-l:ℝ)‖≤
      (N:ℝ)*E+M*((taperRate η 0/4)*δ+8/((N:ℝ)*δ^2))+B+H*(2*η) := by
    have he' : sharpSum-(H:ℂ)*(u-l:ℝ) =
        ((taperSum-(H:ℂ)*W)+(sharpSum-taperSum))+((H:ℂ)*W-(H:ℂ)*(u-l:ℝ)) := by ring
    rw [he']
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hcenter hs)) hM')
  rw [hsharp,←Complex.ofReal_mul,←Complex.ofReal_sub,Complex.norm_real] at hf'
  exact hf'

end
end RootTwoDot.HinzPerronBoxCoordinates

end

section
namespace RootTwoDot.HinzPerronBoxCoordinates
open Set MeasureTheory
open scoped Classical BigOperators Interval
noncomputable section

set_option maxHeartbeats 1800000 in
private theorem clamp_eq_positive_part (x : ℝ) :
    unitClip x=max 0 x-max 0 (x-1) := by
  by_cases h0 : x≤0
  · rw [unitClip,min_eq_right (h0.trans zero_le_one),max_eq_left h0,
      max_eq_left (by linarith : x-1≤0),sub_zero]
  · have h0' : 0≤x := le_of_not_ge h0
    by_cases h1 : x≤1
    · rw [unitClip,min_eq_right h1,max_eq_right h0',max_eq_left (by linarith : x-1≤0),sub_zero]
    · have h1' : 1≤x := le_of_not_ge h1
      rw [unitClip,min_eq_left h1',max_eq_right zero_le_one,max_eq_right h0',
        max_eq_right (by linarith : 0≤x-1)]
      ring

set_option maxHeartbeats 1800000 in
private theorem int_telescope (f : ℤ→ℝ) {a b : ℤ} (hab : a≤b) :
    (∑ j∈Finset.Icc a b,(f j-f (j+1)))=f a-f (b+1) := by
  have he : (∑ j∈Finset.Icc a b,f (j+1))=∑ j∈Finset.Ioc a (b+1),f j := by
    refine Finset.sum_bij (fun j _=>j+1) ?_ ?_ ?_ (fun _ _=>rfl)
    · intro j hj
      have h := Finset.mem_Icc.mp hj
      exact Finset.mem_Ioc.mpr ⟨by omega,by omega⟩
    · intro i _ j _ h
      omega
    · intro j hj
      have h := Finset.mem_Ioc.mp hj
      exact ⟨j-1,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
  have hb : insert (b+1) (Finset.Ioc a b)=Finset.Ioc a (b+1) := by
    ext j
    simp only [Finset.mem_insert,Finset.mem_Ioc]
    omega
  rw [Finset.sum_sub_distrib,he,←Finset.insert_left_Ioc hab,←hb,
    Finset.sum_insert (by simp),Finset.sum_insert (by simp)]
  ring

set_option maxHeartbeats 1800000 in
theorem clip_sum_telescope {a b : ℤ} (hab : a≤b) {x : ℝ}
    (ha : (a:ℝ)≤x) (hb : x≤(b:ℝ)+1) :
    (∑ j∈Finset.Icc a b,unitClip (x-(j:ℝ)))=x-(a:ℝ) := by
  have he (j : ℤ) : unitClip (x-(j:ℝ)) =
      max 0 (x-(j:ℝ))-max 0 (x-((j+1:ℤ):ℝ)) := by
    rw [clamp_eq_positive_part]
    push_cast
    congr 2
    ring
  rw [Finset.sum_congr rfl (fun j _=>he j),int_telescope _ hab,
    max_eq_right (sub_nonneg.mpr ha),Int.cast_add,Int.cast_one,
    max_eq_left (sub_nonpos.mpr hb),sub_zero]



set_option maxHeartbeats 1800000 in
theorem commonLifts_clip_width {r W H Y n : ℝ}
    (hr : 1<r) (hW : 0<W) (hH : 0<H) (hY : 0<Y) (hYn : Y≤n) (hnX : n≤W*H) :
    (∑ j∈commonLifts r W H Y,(unitClip (upperAngle r W n-(j:ℝ))-
      unitClip (lowerAngle r H n-(j:ℝ)))) = Real.log (W*H/n)/Real.log (r^2) := by
  let L := lowerAngle r H Y
  let U := upperAngle r W Y
  let a := ⌈L-1⌉
  let b := ⌊U⌋
  have hn : 0<n := hY.trans_le hYn
  have hP : 0<Real.log (r^2) := Real.log_pos (by nlinarith)
  have hNL : lowerAngle r H n≤upperAngle r W n := by
    have hh : 0≤Real.log (W*H/n)/Real.log (r^2) :=
      div_nonneg (Real.log_nonneg ((le_div_iff₀ hn).mpr (by simpa using hnX))) hP.le
    rw [←box_angle_width hW hH hn] at hh
    linarith
  have hshift : 0≤Real.log (n/Y)/(2*Real.log (r^2)) :=
    div_nonneg (Real.log_nonneg ((le_div_iff₀ hY).mpr (by simpa using hYn))) (by positivity)
  have hLL : L≤lowerAngle r H n := by
    dsimp [L]
    linarith only [shell_lower_diff (r:=r) (H:=H) hY hn,hshift]
  have hUU : upperAngle r W n≤U := by
    dsimp [U]
    linarith only [shell_upper_diff (r:=r) (W:=W) hY hn,hshift]
  have ha : (a:ℝ)≤L := by
    unfold a
    linarith [Int.ceil_lt_add_one (L-1)]
  have hb : U≤(b:ℝ)+1 := (Int.lt_floor_add_one U).le
  have hab : a≤b := by
    apply Int.le_floor.mpr
    exact (ha.trans hLL).trans (hNL.trans hUU)
  have hset : commonLifts r W H Y=Finset.Icc a b := by
    simp [commonLifts,liftIndices,L,U,a,b]
  rw [hset,Finset.sum_sub_distrib,
    clip_sum_telescope hab (ha.trans (hLL.trans hNL)) (hUU.trans hb),
    clip_sum_telescope hab (ha.trans hLL) ((hNL.trans hUU).trans hb),
    show upperAngle r W n-(a:ℝ)-(lowerAngle r H n-(a:ℝ))=upperAngle r W n-lowerAngle r H n by ring,
    box_angle_width hW hH hn]

set_option maxHeartbeats 1800000 in
private theorem log_ratio_integral {A Y : ℝ} (hA : 0<A) (hY : 0<Y) :
    (∫ n in 0..Y,Real.log (A/n))=Y*(1+Real.log (A/Y)) := by
  have he : (∫ n in 0..Y,Real.log (A/n))=∫ n in 0..Y,Real.log A-Real.log n := by
    rw [intervalIntegral.integral_of_le hY.le,intervalIntegral.integral_of_le hY.le]
    exact setIntegral_congr_fun measurableSet_Ioc (fun n hn=>
      Real.log_div hA.ne' (show 0<n from hn.1).ne')
  rw [he,intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_log',
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,integral_log_from_zero,
    Real.log_div hA.ne' hY.ne']
  ring

set_option maxHeartbeats 1800000 in
theorem whole_box_angular_area {r W H : ℝ} (hW : 0<W) (hH : 0<H) :
    (∫ n in 0..W*H,Real.log (W*H/n)/Real.log (r^2))=W*H/Real.log (r^2) := by
  have hA := mul_pos hW hH
  rw [intervalIntegral.integral_div,log_ratio_integral hA hA,div_self hA.ne',Real.log_one,add_zero,mul_one]

set_option maxHeartbeats 1800000 in
theorem low_box_angular_area {r W H Y : ℝ} (hW : 0<W) (hH : 0<H) (hY : 0<Y) :
    (∫ n in 0..Y,Real.log (W*H/n)/Real.log (r^2))=
      Y*(1+Real.log (W*H/Y))/Real.log (r^2) := by
  rw [intervalIntegral.integral_div,log_ratio_integral (mul_pos hW hH) hY]

set_option maxHeartbeats 1800000 in
theorem whole_box_angular_area_normalized {r W H : ℝ} (_hr : 1<r) (hW : 0<W) (hH : 0<H) :
    (∫ n in 0..W*H,Real.log (W*H/n)/Real.log (r^2))=W*H/(2*Real.log r) := by
  rw [whole_box_angular_area hW hH,Real.log_pow]
  norm_num

set_option maxHeartbeats 1800000 in
private theorem shell_log_ratio_integral {A Y X : ℝ} (hA : 0<A) (hY : 0<Y) (hYX : Y≤X) :
    (∫ n in Y..X,Real.log (A/n)) =
      X*(1+Real.log (A/X))-Y*(1+Real.log (A/Y)) := by
  have hX : 0<X := hY.trans_le hYX
  have he : (∫ n in Y..X,Real.log (A/n))=∫ n in Y..X,Real.log A-Real.log n := by
    rw [intervalIntegral.integral_of_le hYX,intervalIntegral.integral_of_le hYX]
    exact setIntegral_congr_fun measurableSet_Ioc (fun n hn=>Real.log_div hA.ne'
      (hY.trans (show Y<n from hn.1)).ne')
  rw [he,intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_log',
    intervalIntegral.integral_const,smul_eq_mul,integral_log,Real.log_div hA.ne' hX.ne',
    Real.log_div hA.ne' hY.ne']
  ring




set_option maxHeartbeats 1800000 in
theorem shell_frozen_area_bound {r A Y X : ℝ}
    (hr : 1<r) (hA : 0<A) (hY : 0<Y) (hYX : Y≤X) :
    let E := (∫ n in Y..X,Real.log (A/n)/Real.log (r^2)) -
      (X-Y)*(Real.log (A/X)/Real.log (r^2))
    0≤E ∧ E≤(X-Y)*(Real.log (X/Y)/Real.log (r^2)) := by
  have hX := hY.trans_le hYX
  have hP : 0<Real.log (r^2) := Real.log_pos (by nlinarith)
  have he : (∫ n in Y..X,Real.log (A/n)/Real.log (r^2)) -
      (X-Y)*(Real.log (A/X)/Real.log (r^2)) =
        (X-Y-Y*Real.log (X/Y))/Real.log (r^2) := by
    rw [intervalIntegral.integral_div,shell_log_ratio_integral hA hY hYX,
      Real.log_div hA.ne' hX.ne',Real.log_div hA.ne' hY.ne',Real.log_div hX.ne' hY.ne']
    ring
  dsimp
  rw [he]
  have hL := Real.log_le_sub_one_of_pos (div_pos hX hY)
  have hU := Real.one_sub_inv_le_log_of_pos (div_pos hX hY)
  have hlow : Y*Real.log (X/Y)≤X-Y := by
    have h := mul_le_mul_of_nonneg_left hL hY.le
    have he' : Y*(X/Y-1)=X-Y := by field_simp
    exact h.trans_eq he'
  have hupp : X-Y≤X*Real.log (X/Y) := by
    have h := mul_le_mul_of_nonneg_left hU hX.le
    have he' : X*(1-(X/Y)⁻¹)=X-Y := by rw [inv_div]; field_simp
    exact he'.symm.le.trans h
  refine ⟨div_nonneg (sub_nonneg.mpr hlow) hP.le,?_⟩
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hP.le
  linarith only [hupp,show (X-Y)*Real.log (X/Y)= X*Real.log (X/Y)-Y*Real.log (X/Y) by ring]

set_option maxHeartbeats 1800000 in
def angularAreaPrimitive (r A n : ℝ) : ℝ :=
  n*(1+Real.log (A/n))/Real.log (r^2)

set_option maxHeartbeats 1800000 in
theorem angularAreaPrimitive_top {r A : ℝ} (hA : 0<A) :
    angularAreaPrimitive r A A=A/Real.log (r^2) := by
  simp [angularAreaPrimitive,hA.ne']

set_option maxHeartbeats 1800000 in
theorem shellArea_primitive {r A Y X : ℝ} (hA : 0<A) (hY : 0<Y) (hYX : Y≤X) :
    (∫ n in Y..X,Real.log (A/n)/Real.log (r^2))=
      angularAreaPrimitive r A X-angularAreaPrimitive r A Y := by
  rw [intervalIntegral.integral_div,shell_log_ratio_integral hA hY hYX]
  unfold angularAreaPrimitive
  ring

end
end RootTwoDot.HinzPerronBoxCoordinates

end

section
namespace RootTwoDot.HinzPerronBoxCoordinates
open Set Complex
open HinzVaughan HinzDivisorMoment HinzMitsuiModes HinzMitsuiAngle
  HinzMitsuiShifted HinzFejerArcTaper HinzMitsuiUnweightedSector
open scoped Classical BigOperators
noncomputable section

set_option maxHeartbeats 2200000 in
def principalShell {r s : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r)
    (W H Y X : ℝ) (j : ℤ) : ℂ :=
  ∑ J∈primeAnnulus Y X,(Real.log (normI J):ℂ)*
    shellTest r W H (normI J) (canonicalAngle ht hn hr J) 0 j

set_option maxHeartbeats 2200000 in
def frozenLiftWidth (r W H X : ℝ) (j : ℤ) : ℝ :=
  unitClip (upperAngle r W X-(j:ℝ))-unitClip (lowerAngle r H X-(j:ℝ))

set_option maxHeartbeats 2200000 in
theorem actual_principal_shell_bound {r s D : ℝ}
    (ht : r+s=2) (hn : r*s= -1) (hr : 1<r) (hD : 0≤D)
    (hModes : PrincipalModeBounds ht hn hr D) :
    ∃ k Y₀ : ℝ, 0<k ∧ 1≤Y₀ ∧ ∀ W H Y X : ℝ, 0<W → 0<H → Y₀≤Y →
      Y≤X → X≤W*H → ∀ (N : ℕ), 0<N → (N:ℝ)≤(Real.log Y)^D →
      ∀ η δ : ℝ, 0<η → 0<δ → ∀ j : ℤ,
      ‖principalShell ht hn hr W H Y X j-((X-Y)*frozenLiftWidth r W H X j:ℝ)‖ ≤
      (N:ℝ)*(2*X*Real.exp (-k*Real.sqrt (Real.log Y)))+
        ((idealDensity r s*(X-Y)+68*Real.sqrt X)*Real.log X)*
          ((taperRate η 0/4)*δ+8/((N:ℝ)*δ^2))+
        (idealDensity r s*(X-Y)*(Real.log (X/Y)/Real.log (r^2)+3*η)+272*Real.sqrt X)*Real.log X+
        (X-Y)*(2*η) := by
  obtain ⟨k,Y₀,hk,hY₀,harc⟩ := principal_annular_sharp_arc ht hn hr hD hModes
  refine ⟨k,Y₀,hk,hY₀,?_⟩
  intro W H Y X hW hH hYY hYX hWH N hN hND η δ hη hδ j
  have hY := hY₀.trans hYY
  let l := unitClip (lowerAngle r H X-(j:ℝ))
  let u := unitClip (upperAngle r W X-(j:ℝ))
  let θ := canonicalAngle ht hn hr
  let G := ∑ J∈primeAnnulus Y X,(Real.log (normI J):ℂ)*sharpTest l u 0 (θ J)
  let F := principalShell ht hn hr W H Y X j
  let C := (((X-Y)*(u-l):ℝ):ℂ)
  have hX : 0<X := zero_lt_one.trans_le (hY.trans hYX)
  have hP : 0<Real.log (r^2) := Real.log_pos (by nlinarith)
  have hL : 0≤Real.log (W*H/X)/Real.log (r^2) :=
    div_nonneg (Real.log_nonneg ((le_div_iff₀ hX).mpr (by simpa using hWH))) hP.le
  have hwid := box_angle_width (r:=r) hW hH hX
  have hlu : l≤u := unitClip_mono (by linarith)
  have h1 := harc Y hYY X hYX N hN hND l u (unitClip_lower _) hlu (unitClip_upper _) η δ hη hδ
  have hG : G=Complex.ofReal (∑ J∈primeAnnulus Y X with θ J∈Ico l u,Real.log (normI J)) := by
    unfold G
    rw [Complex.ofReal_sum,Finset.sum_filter]
    refine Finset.sum_congr rfl (fun J _=>?_)
    by_cases h : θ J∈Ico l u <;> simp [sharpTest,h,wave]
  rw [←Real.norm_eq_abs,←Complex.norm_real,Complex.ofReal_sub,←hG] at h1
  change ‖G-C‖≤_ at h1
  have h2 := shell_reference_error (W:=W) (H:=H) (t:=0)
    ht hn hr hY hYX hη (w:=fun _=>1) (fun _=>by simp) j
  simp only [mul_one] at h2
  change ‖F-G‖≤_ at h2
  change ‖F-C‖≤_
  calc
    _ = ‖(F-G)+(G-C)‖ := by congr 1; ring
    _ ≤ ‖F-G‖+‖G-C‖ := norm_add_le _ _
    _ ≤ _ := (add_le_add h2 h1).trans_eq (by ring)

end
end RootTwoDot.HinzPerronBoxCoordinates

end
