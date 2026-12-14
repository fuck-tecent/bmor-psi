import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part075
import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part024
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

section
namespace RootTwoDot.HinzDirectAPConditional
open HinzVaughan HinzDivisorMoment HinzScalarPrimeInputs HinzWeightedAPRow HinzWeightedAPConditional
open HinzDeweightMeasures HinzUnweightAPPoint GoldenTypeI GoldenDirectSieve
open scoped Classical BigOperators





theorem direct_AP (sw : NonprincipalPrimeSW) (pnt : UnitPrimePNT) (A : ℕ) :
    ∃ X₀ : ℝ, 1≤X₀ ∧
    ∀ {r s : ℝ} (tr : r+s=2) (nm : r*s= -1), 1<r →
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
end RootTwoDot.HinzDirectAPConditional

end

section
namespace RootTwoDot.HinzWeightedFinalBridge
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

theorem regulator_times_log4_gt_one {r s : ℝ} (ht : r+s=2) (hn : r*s= -1) (hr : 1<r) :
    1<(2*Real.log r)*Real.log 4 := by
  have hR : (8/5:ℝ)<r := (by norm_num : (8/5:ℝ)<2).trans
    (HinzBridge.roots_bounds ht hn hr).1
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

theorem direct_integral_between {r s W H : ℝ} (ht : r+s=2) (hn : r*s= -1)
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
    (ht : r+s=2) (hn : r*s= -1) (hr : 1<r) (hε : 0<ε) :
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

end RootTwoDot.HinzWeightedFinalBridge

end

section
namespace RootTwoDot.HinzWeightedFinalBridge
open GoldenTypeI GoldenDirectSieve HinzDeweightMeasures HinzScalarPrimeInputs
  HinzVaughan HinzDivisorMoment
open scoped Classical BigOperators

theorem balanced_direct_AP_remainders_of_primeSW (sw : NonprincipalPrimeSW) (pnt : UnitPrimePNT) :
    ∃ X₀ : ℝ, 1<X₀ ∧ ∀ {r s : ℝ} (ht : r+s=2) (hn : r*s= -1) (_hr1 : 1<r)
      (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ),
      let W := σ r ξ
      let H := σ s ξ
      let x := W*H
      let Iξ := paperIntegral W H/(2*Real.log r)
      X₀≤x → W+H≤4*Real.sqrt x →
      lemma2R₀ ht hn ξ hr hs Iξ 147 (lemma2PaperZ x) ⊤ +
        (∑ p∈lemma2PaperPrimes ξ x,lemma2R₀ ht hn ξ hr hs Iξ 147 (lemma2PaperZ x) p) ≤
          lemmaOneConstant*x/(lemma2L x)^3 := by
  obtain ⟨Y,hY,hAP⟩ := HinzDirectAPConditional.direct_AP sw pnt 20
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

end RootTwoDot.HinzWeightedFinalBridge

end
