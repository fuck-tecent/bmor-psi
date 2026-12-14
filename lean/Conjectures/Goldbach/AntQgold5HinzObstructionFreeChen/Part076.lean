import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part075
import Mathlib.Analysis.Complex.ExponentialBounds
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part069
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part024
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part065
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part062
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

section
namespace GoldbachDot.HinzDirectAPConditional
open HinzVaughan HinzDivisorMoment HinzScalarPrimeInputs HinzWeightedAPRow HinzWeightedAPConditional
open HinzDeweightMeasures HinzUnweightAPPoint GoldenTypeI GoldenDirectSieve
open scoped Classical BigOperators

 



theorem direct_AP (sw : NonprincipalPrimeSW) (pnt : UnitPrimePNT) (A : ℕ) :
    ∃ X₀ : ℝ, 1≤X₀ ∧
    ∀ {r s : ℝ} (tr : r+s=1) (nm : r*s= -1), 1<r →
    ∀ (ξ : GI) (hw : 0<σ r ξ) (hh : 0<σ s ξ) {Q : ℝ},
    let W:=σ r ξ; let H:=σ s ξ; let x:=W*H; let L:=1+Real.log x
    X₀≤x → W+H≤4*Real.sqrt x → 1≤Q → Q≤Real.sqrt x/L^(5*A+47) →
    DirectAPInput tr nm ξ hw hh (paperIntegral W H/(2*Real.log r)) Q (x/L^A) := by
  obtain ⟨C,X₁,hC,hX₁,hbase⟩:=weighted_AP sw pnt (A+1)
  let V:=max (max X₁ 64) (Real.exp (4*C+40))
  refine ⟨V,hX₁.trans ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  intro r s tr nm hr ξ hw hh Q
  dsimp only
  intro hx hbal hQ hQ'
  let W:=σ r ξ; let H:=σ s ξ; let x:=W*H; let L:=1+Real.log x
  change V≤x at hx
  have hx' : X₁≤x:=((le_max_left X₁ 64).trans (le_max_left _ _)).trans hx
  have hx64 : 64≤x:=((le_max_right X₁ 64).trans (le_max_left _ _)).trans hx
  have hx1:=hX₁.trans hx'
  have hx0:=zero_lt_one.trans_le hx1
  have hL : 4*C+40≤L := by
    have he := Real.log_le_log (Real.exp_pos _) ((le_max_right (max X₁ 64) _).trans hx)
    rw [Real.log_exp] at he; dsimp [L]; linarith
  have hl2 : 2≤L := by linarith
  have hl : 1≤L := by linarith
  have hp := zero_lt_one.trans_le hl
  have hs8 : 8≤Real.sqrt x := Real.le_sqrt_of_sq_le (by nlinarith)
  have hs0:=Real.sqrt_pos.mpr hx0
  have hsq:=Real.sq_sqrt hx0.le
  have hHmax : H≤4*Real.sqrt x := by change W+H≤_ at hbal; linarith
  have hWmax : W≤4*Real.sqrt x := by change W+H≤_ at hbal; linarith
  have hW : 2≤W := by
    by_contra! hW'
    have he := mul_lt_mul_of_pos_right hW' hh
    change x<2*H at he
    nlinarith [mul_nonneg hs0.le (by linarith : 0≤Real.sqrt x-8)]
  have hH : 2≤H := by
    by_contra! hH'
    have he:=mul_lt_mul_of_pos_left hH' hw
    change x<W*2 at he
    nlinarith [mul_nonneg hs0.le (by linarith : 0≤Real.sqrt x-8)]
  let S:=(bounded Q).filter (coprimeResidue ξ)
  have hS {q} (hm : q∈S) := (mem_bounded (zero_le_one.trans hQ)).mp (Finset.mem_filter.mp hm).1
  have hP := hbase tr nm hr hw hh hx' hl2 hQ (by simpa only [show 5*(A+1)+42=5*A+47 by omega] using hQ')
    S (fun _ hm=>hS hm)
  have hK : (S.card:ℝ)≤4*Q := (card_real tr nm hr (zero_lt_one.trans_le hQ) S (fun _ hm=>hS hm)).trans (by linarith)
  have hQ's : Q≤Real.sqrt x/L^(A+1) := hQ'.trans (div_le_div_of_nonneg_left hs0.le (pow_pos hp _)
    (pow_le_pow_right₀ hl (by omega : A+1≤5*A+47)))
  have hcost : 2*(W+H)+2≤10*Real.sqrt x := by change W+H≤_ at hbal; linarith
  have hE : (S.card:ℝ)*(2*(W+H)+2)≤40*x/L^(A+1) := by
    calc
      _ ≤ (4*(Real.sqrt x/L^(A+1)))*(10*Real.sqrt x) := mul_le_mul (hK.trans (mul_le_mul_of_nonneg_left hQ's (by norm_num)))
        hcost (by positivity) (by positivity)
      _ = _ := by field_simp [hp.ne']; nlinarith
  have hpoint (q) (hq : q∈S):=paper_point tr nm hr ξ hw hh hW hH q (hS hq).1 (Finset.mem_filter.mp hq).2
  unfold DirectAPInput; change ∑ q∈S,directError tr nm ξ hw hh (paperIntegral W H/(2*Real.log r)) q ≤ x/L^A
  calc
    _ ≤ ∑ q∈S,(4*apMax tr nm hw hh q+(2*(W+H)+2)) := Finset.sum_le_sum hpoint
    _ ≤ 4*(C*x/L^(A+1)) +40*x/L^(A+1) := by
      rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hP (by norm_num)) hE
    _ = (4*C+40)*x/L^(A+1) := by ring
    _ ≤ L*x/L^(A+1) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hL hx0.le) (pow_nonneg hp.le _)
    _ = _ := by rw [pow_succ]; field_simp [hp.ne']
end GoldbachDot.HinzDirectAPConditional

end

section
namespace GoldbachDot.HinzWeightedFinalBridge
open Set MeasureTheory MeasureTheory.Measure HinzRectangleTransfer HinzDeweightMeasures
  GoldenTypeI HinzVaughan HinzDivisorMoment
open scoped ENNReal NNReal Interval

theorem sides_support_closed (W H : ℝ) :
    ∀ᵐ z ∂sides W H, z.1∈Icc 2 W ∧ z.2∈Icc 2 H := by
  unfold sides
  apply (ae_prod_iff_ae_ae ((measurableSet_Icc.prod measurableSet_Icc))).mpr
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc 2 W) measurableSet_Ioc] with u hu
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc 2 H) measurableSet_Ioc] with v hv
  exact ⟨⟨hu.1.le,hu.2⟩,⟨hv.1.le,hv.2⟩⟩

theorem paperIntegral_bounds {W H : ℝ} (hW : 2≤W) (hH : 2≤H) :
    ((W-2)*(H-2))/(Real.log (W*H))≤paperIntegral W H ∧
    paperIntegral W H≤((W-2)*(H-2))/(Real.log 4) := by
  let μ := sides W H
  let f : Plane→ℝ := fun z=>(Real.log (z.1*z.2))⁻¹
  have h4 : 0<Real.log 4 := Real.log_pos (by norm_num)
  have h4X : (4:ℝ)≤W*H := by
    calc
      (4:ℝ) = (2:ℝ)*2 := by norm_num
      _ ≤ _ := mul_le_mul hW hH (by norm_num) (by linarith)
  have hX : 0<Real.log (W*H) := h4.trans_le (Real.log_le_log (by norm_num) h4X)
  have hF : ∀ᵐ z ∂μ, (Real.log (W*H))⁻¹≤f z ∧ f z≤(Real.log 4)⁻¹ := by
    filter_upwards [sides_support_closed W H] with z hz
    have hL : (4:ℝ)≤z.1*z.2 := by
      calc
        (4:ℝ)=(2:ℝ)*2 := by norm_num
        _ ≤ _ := mul_le_mul hz.1.1 hz.2.1 (by norm_num) (by linarith [hz.1.1])
    have hU : z.1*z.2≤W*H := mul_le_mul hz.1.2 hz.2.2 (by linarith [hz.2.1]) (by linarith)
    have hpos : 0<z.1*z.2 := lt_of_lt_of_le (by norm_num) hL
    have hLo := Real.log_le_log (by norm_num : (0:ℝ)<4) hL
    have hUp := Real.log_le_log hpos hU
    exact ⟨inv_anti₀ (h4.trans_le hLo) hUp,inv_anti₀ h4 hLo⟩
  have hI : Integrable f μ := by
    apply (integrable_const (μ:=μ) ((Real.log 4)⁻¹)).mono'
      ((Real.measurable_log.comp (measurable_fst.mul measurable_snd)).inv.aestronglyMeasurable)
    filter_upwards [hF] with z hz
    change ‖f z‖≤_
    rw [Real.norm_eq_abs,abs_of_nonneg ((inv_pos.mpr hX).le.trans hz.1)]
    exact hz.2
  have hMass : μ.real univ=(W-2)*(H-2) := by
    have h : (univ:Set Plane)=(univ:Set ℝ) ×ˢ (univ:Set ℝ) := by rw [univ_prod_univ]
    unfold μ sides
    rw [h,measureReal_prod_prod,measureReal_restrict_apply MeasurableSet.univ,
      measureReal_restrict_apply MeasurableSet.univ,univ_inter,univ_inter,Real.volume_real_Ioc,
      Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hW),max_eq_left (sub_nonneg.mpr hH)]
  have h₁ := integral_mono_ae (integrable_const (μ:=μ) ((Real.log (W*H))⁻¹)) hI
    (hF.mono fun _ h=>h.1)
  have h₂ := integral_mono_ae hI (integrable_const (μ:=μ) ((Real.log 4)⁻¹))
    (hF.mono fun _ h=>h.2)
  have h := side_charge hW hH
  change (∫ z,f z ∂μ)=paperIntegral W H at h
  rw [h,integral_const,hMass,smul_eq_mul] at h₁ h₂
  simpa only [div_eq_mul_inv] using And.intro h₁ h₂

theorem regulator_times_log4_gt_one {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) :
    1<(2*Real.log r)*Real.log 4 := by
  have hrr : r*r=1+r := by linear_combination r*ht-hn
  have hR : (8/5:ℝ)<r := by
    by_contra! h
    have hh := mul_nonneg (sub_nonneg.mpr h) (show 0≤r+3/5 by linarith)
    nlinarith only [hh,hrr]
  have hr0 : 0<r := by linarith
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hr0)
  rw [Real.log_inv] at hl
  have hri : r⁻¹<5/8 := by
    exact (inv_lt_inv₀ hr0 (show 0<(8/5:ℝ) by norm_num)).2 hR |>.trans_eq (by norm_num)
  have hlog : (3/8:ℝ)<Real.log r := by linarith
  have h4 : (4/3:ℝ)<Real.log 4 := by
    rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_gt_d9]
  nlinarith only [hlog,h4,mul_pos (by linarith : (0:ℝ)<2*Real.log r-3/4)
    (by linarith : (0:ℝ)<Real.log 4-4/3)]

theorem direct_integral_between {r s W H : ℝ} (ht : r+s=1) (hn : r*s= -1)
    (hr : 1<r) (hW : 2≤W) (hH : 2≤H) :
    ((W-2)*(H-2))/(2*Real.log r*Real.log (W*H)) ≤ paperIntegral W H/(2*Real.log r) ∧
      paperIntegral W H/(2*Real.log r)≤W*H := by
  have hp : 0<2*Real.log r := by positivity [Real.log_pos hr]
  obtain ⟨h₁,h₂⟩ := paperIntegral_bounds hW hH
  have hR := regulator_times_log4_gt_one ht hn hr
  have ha : 0≤(W-2)*(H-2) := mul_nonneg (sub_nonneg.mpr hW) (sub_nonneg.mpr hH)
  constructor
  · have h := div_le_div_of_nonneg_right h₁ hp.le
    convert h using 1
    ring
  · calc
      _ ≤ ((W-2)*(H-2)/Real.log 4)/(2*Real.log r) := div_le_div_of_nonneg_right h₂ hp.le
      _ = (W-2)*(H-2)/((2*Real.log r)*Real.log 4) := by ring
      _ ≤ (W-2)*(H-2) := div_le_self ha hR.le
      _ ≤ W*H := mul_le_mul (sub_le_self _ (by norm_num)) (sub_le_self _ (by norm_num))
        (sub_nonneg.mpr hH) (by linarith)

theorem balanced_direct_integral_eventual {r s ε : ℝ}
    (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) (hε : 0<ε) :
    ∃ X₀ : ℝ, 1<X₀ ∧ ∀ W H : ℝ, 0<W → 0<H → X₀≤W*H →
      W+H≤4*Real.sqrt (W*H) →
      (1-ε)*(W*H/(2*Real.log r*Real.log (W*H))) ≤ paperIntegral W H/(2*Real.log r) := by
  let X₀ := max 64 ((8/ε)^2)
  refine ⟨X₀,lt_of_lt_of_le (by norm_num) (le_max_left _ _),?_⟩
  intro W H hW0 hH0 hX hBal
  let x := W*H
  have hx64 : 64≤x := (le_max_left _ _).trans hX
  have hx1 : 1<x := (by norm_num : (1:ℝ)<64).trans_le hx64
  have hx0 := zero_lt_one.trans hx1
  have h8 : 8≤Real.sqrt x := Real.le_sqrt_of_sq_le (by norm_num; exact hx64)
  have hb : 8/ε≤Real.sqrt x := Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hX)
  have hs := Real.sq_sqrt hx0.le
  have hp : 0<2*Real.log r*Real.log x := by positivity [Real.log_pos hr,Real.log_pos hx1]
  have hW : 2≤W := by
    by_contra! h
    have h' : x<2*H := mul_lt_mul_of_pos_right h hH0
    nlinarith [mul_nonneg (Real.sqrt_nonneg x) (sub_nonneg.mpr h8)]
  have hH : 2≤H := by
    by_contra! h
    have h' : x<W*2 := mul_lt_mul_of_pos_left h hW0
    nlinarith [mul_nonneg (Real.sqrt_nonneg x) (sub_nonneg.mpr h8)]
  have he : 8≤Real.sqrt x*ε := (div_le_iff₀ hε).mp hb
  have hef : 8*Real.sqrt x≤ε*x := by
    have hh := mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg x)
    nlinarith only [hh,congrArg (fun t : ℝ=>ε*t) hs]
  have hA : (1-ε)*x≤(W-2)*(H-2) := by
    change (1-ε)*(W*H)≤_
    change 8*Real.sqrt x≤ε*(W*H) at hef
    nlinarith only [hef,hBal]
  calc
    _ = ((1-ε)*x)/(2*Real.log r*Real.log x) := by ring
    _ ≤ ((W-2)*(H-2))/(2*Real.log r*Real.log x) := div_le_div_of_nonneg_right hA hp.le
    _ ≤ _ := (direct_integral_between ht hn hr hW hH).1

end GoldbachDot.HinzWeightedFinalBridge

end

section
namespace GoldbachDot.HinzWeightedFinalBridge
open GoldenTypeI GoldenDirectSieve HinzDeweightMeasures HinzScalarPrimeInputs
  HinzVaughan HinzDivisorMoment
open scoped Classical BigOperators

theorem balanced_direct_AP_remainders (pnt : UnitPrimePNT) :
    ∃ X₀ : ℝ, 1<X₀ ∧ ∀ {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr1 : 1<r)
      (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ),
      let W := σ r ξ
      let H := σ s ξ
      let x := W*H
      let Iξ := paperIntegral W H/(2*Real.log r)
      X₀≤x → W+H≤4*Real.sqrt x →
      lemma2R₀ ht hn ξ hr hs Iξ 147 (lemma2PaperZ x) ⊤ +
        (∑ p∈lemma2PaperPrimes ξ x,lemma2R₀ ht hn ξ hr hs Iξ 147 (lemma2PaperZ x) p) ≤
          lemmaOneConstant*x/(lemma2L x)^3 := by
  obtain ⟨Y,hY,hAP⟩ := HinzDirectAPConditional.direct_AP
    HinzPerronBoxCoordinates.nonprincipalPrimeSW_verified pnt 20
  let X := max Y (max 64 (Real.exp ((24*147:ℝ)^2)))
  refine ⟨X,lt_of_lt_of_le (by norm_num : (1:ℝ)<64) ((le_max_left _ _).trans (le_max_right _ _)),?_⟩
  intro r s ht hn hr1 ξ hr hs W H x Iξ hX hbal
  have hX64 : 64≤x := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hx : 1≤x := le_trans (by norm_num) hX64
  have hx0 : 0<x := zero_lt_one.trans_le hx
  have hExp : Real.exp ((24*147:ℝ)^2)≤x := ((le_max_right _ _).trans (le_max_right _ _)).trans hX
  have hL : ((24:ℝ)*(147:ℕ))^2≤lemma2L x := by
    have h := Real.log_le_log (Real.exp_pos _) hExp
    rw [Real.log_exp] at h
    unfold lemma2L
    push_cast
    linarith only [h]
  have h8 : 8≤Real.sqrt x := Real.le_sqrt_of_sq_le (by norm_num; exact hX64)
  have hq : (Real.sqrt x)^2=x := Real.sq_sqrt hx0.le
  have hW : 2≤W := by
    by_contra! h
    have h' : x<2*H := mul_lt_mul_of_pos_right h hs
    nlinarith [mul_nonneg (Real.sqrt_nonneg x) (sub_nonneg.mpr h8)]
  have hH : 2≤H := by
    by_contra! h
    have h' : x<W*2 := mul_lt_mul_of_pos_left h hr
    nlinarith [mul_nonneg (Real.sqrt_nonneg x) (sub_nonneg.mpr h8)]
  obtain ⟨hI₀,hIx⟩ := direct_integral_between ht hn hr1 hW hH
  have hi : 0≤Iξ := (div_nonneg (mul_nonneg (sub_nonneg.mpr hW) (sub_nonneg.mpr hH))
    (mul_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hr1.le)) (Real.log_nonneg hx))).trans hI₀
  have hQ : 1≤lemma2Level x 147 :=
    (Real.one_le_rpow hx (by norm_num : (0:ℝ)≤1/3)).trans
      (lemma2_one_third_le_level hx (by norm_num) hL)
  have hAP' := hAP ht hn hr1 ξ hr hs ((le_max_left _ _).trans hX) hbal hQ
    (show lemma2Level x 147≤Real.sqrt x/(1+Real.log x)^(5*20+47) from le_rfl)
  exact lemma2_p349_R₀_log_saving ht hn hr1 ξ hr hs Iξ 147 147
    (by norm_num) (by norm_num) hi hIx hL hAP'

end GoldbachDot.HinzWeightedFinalBridge

end

section
namespace GoldbachDot.HinzMitsuiCenteredFejer
open Complex MeasureTheory AddCircle Set HinzFejerKernel HinzFejerArcTaper
open scoped Classical BigOperators NNReal
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1800000 in
theorem centered_approx_bound {ι : Type*} (S : Finset ι) (w : ι→ℂ)
    (p : ι→HinzFejerKernel.T) {N : ℕ} (hN : 0<N)
    (f : C(HinzFejerKernel.T,ℂ)) (H : ℂ) {R E : ℝ} (hR : 0≤R) (hE : 0≤E)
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
end GoldbachDot.HinzMitsuiCenteredFejer

end

section
namespace GoldbachDot.HinzMitsuiPerronSlope
open Complex Real Filter Asymptotics
open HinzWeightedDiskData HinzFiniteHolomorphicGrowth HinzPrincipalComplexSlope
  HinzGoldenSlope HinzMitsuiRealQuadraticStrip HinzVaughan HinzMitsuiAngle HinzMitsuiShifted
  HinzMitsuiFiniteContinuation HinzAbelContinuation
open HinzMitsuiPrincipalDeletion
open scoped Topology

 


set_option maxHeartbeats 1200000 in
theorem principal_angular_perron_polylog {r s B : ℝ}
    (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) (hB : 0≤B) :
    ∃ k K : ℝ, 0<k ∧ 0<K ∧
      ∀ (L : ℝ), 1≤L → ∀ (Q : Ideal GI) [Finite (GI⧸Q)], Q≠⊥ →
        (Nat.card (GI⧸Q):ℝ)≤L^B →
        ∀ j : ℤ, j≠0 → |(j:ℝ)|≤L^B →
          (1 : MulChar (GI⧸Q) ℂ) (Ideal.Quotient.mk Q (periodUnit:GI))*wave j 1=1 →
        ∀ x y : ℝ, 1-k/Real.sqrt L≤x → x≤1+1/L → |y|≤Real.exp (Real.sqrt L) →
          ‖logDeriv (removedAngular ht hn hr j Q) ((x:ℂ)+I*(y:ℂ))‖≤K*L := by
  obtain ⟨C,δ,hC,hδ,hSlope⟩ := principal_angular_perron_slope ht hn hr
  let P := polylogEnvelopeConstant r s B
  have hP : 0<P := polylogEnvelopeConstant_pos r s hB
  let A := 1+3*C+9*HinzHorizontalZeroBound.diskConstant*P
  have hA : 0<A := by unfold A; positivity [HinzHorizontalZeroBound.diskConstant_pos]
  let k := min (1/8:ℝ) (δ/(2*A))
  have hk : 0<k := lt_min (by norm_num) (div_pos hδ (by positivity))
  have hks : k≤1/8 := min_le_left _ _
  have hkδ : k≤δ/(2*A) := min_le_right _ _
  let J := Real.log (14/13:ℝ)
  have hJ : 0<J := Real.log_pos (by norm_num)
  let K := (2000+(14+k⁻¹)/J)*P
  have hK : 0<K := by unfold K; positivity
  refine ⟨k,K,hk,hK,?_⟩
  intro L hL Q _ hQ hm' j hj ht₁ hCompat x y hx hx' hy
  let t : ℝ := j
  let m : ℝ := Nat.card (GI⧸Q)
  have hm : 1≤m := by
    change (1:ℝ)≤(Nat.card (GI⧸Q):ℝ)
    exact_mod_cast (show 1≤Nat.card (GI⧸Q) from Nat.card_pos)
  let S := Real.sqrt L
  let T := Real.exp S
  let η := k/S
  have hS1 : 1≤S := Real.one_le_sqrt.mpr hL
  have hSp : 0<S := by linarith
  have hT : 0≤T := Real.exp_nonneg _
  have hη : 0<η := div_pos hk hSp
  have hηs : η≤1/8 := (div_le_self hk.le hS1).trans hks
  have hηS : η*S=k := div_mul_cancel₀ _ hSp.ne'
  have hx2 : x≤2 := hx'.trans (by linarith [div_le_self (show (0:ℝ)≤1 by norm_num) hL])
  have hlog : commonLog r s m t (T+2)≤P*S := commonLog_polylog_cutoff hB hL hm hm' ht₁
  have hEr : allModeError r s C m t (T+2)≤A*S := by
    refine (allModeError_log_envelope hC.le hm).trans ?_
    have hh := mul_le_mul_of_nonneg_left hlog
      (show 0≤9*HinzHorizontalZeroBound.diskConstant by positivity [HinzHorizontalZeroBound.diskConstant_pos])
    have hh' := le_mul_of_one_le_right (show 0≤1+3*C by linarith) hS1
    unfold A
    nlinarith only [hh,hh']
  have hEpos : 0<allModeError r s C m t (T+2) :=
    zero_lt_one.trans_le (allModeError_ge_one hC.le hm)
  have hWidth : 2*η≤δ/allModeError r s C m t (T+2) := by
    apply (le_div_iff₀ hEpos).mpr
    calc
      _ ≤ 2*η*(A*S) := mul_le_mul_of_nonneg_left hEr (by positivity)
      _ = k*(2*A) := by
        have he := congrArg (fun z : ℝ=>z*(2*A)) hηS
        convert he using 1 <;> ring
      _ ≤ _ := (le_div_iff₀ (by positivity)).mp hkδ
  have hslope := hSlope Q hQ j hj hCompat T η hT hη hηs hWidth x y hx hx2 hy
  have hLg : Real.log (majorant (growth m t) T)+(∑' p : HinzGoldenSlope.PS,(N p)^(-2:ℝ))+1≤P*S := by
    have ht2 : |t|≤2*|t| := by linarith [abs_nonneg t]
    have hT2 : |T|≤2*|T+2| := by rw [abs_of_nonneg hT,abs_of_nonneg (by linarith)]; linarith
    exact (raw_log_of_disk_envelope hm
      (zero_lt_one.trans_le (majorant_ge_one (growth_ge_one hm)))
      (majorant_modeSize hm ht2 hT2)).trans hlog
  have hSc : slopeConstant η≤(2000+(14+k⁻¹)/J)*S := by
    unfold slopeConstant
    change 2000+(14+η⁻¹)/J≤_
    rw [show η⁻¹=S*k⁻¹ by unfold η; rw [inv_div,div_eq_mul_inv]]
    have h1 : 2000≤2000*S := by linarith
    have h2 : 14+S*k⁻¹≤(14+k⁻¹)*S := by nlinarith only [hS1]
    have h3 := div_le_div_of_nonneg_right h2 hJ.le
    calc
      _ ≤ 2000*S+((14+k⁻¹)*S)/J := add_le_add h1 h3
      _ = _ := by ring
  have hLp : 0≤Real.log (majorant (growth m t) T)+(∑' p : HinzGoldenSlope.PS,(N p)^(-2:ℝ))+1 := by
    have h := Real.log_nonneg (majorant_ge_one (y:=T) (growth_ge_one (t:=t) hm))
    have hh : 0≤(∑' p : HinzGoldenSlope.PS,(N p)^(-2:ℝ)) :=
      tsum_nonneg (fun p=>Real.rpow_nonneg (by linarith [N_ge_two p]) _)
    linarith
  refine hslope.trans ((mul_le_mul hSc hLg hLp
    (by have h := inv_nonneg.mpr hk.le; positivity)).trans_eq ?_)
  unfold K
  have hp : S*S=L := Real.mul_self_sqrt (zero_le_one.trans hL)
  nlinarith only [congrArg (fun z : ℝ=>((2000+(14+k⁻¹)/J)*P)*z) hp]

end GoldbachDot.HinzMitsuiPerronSlope

end
