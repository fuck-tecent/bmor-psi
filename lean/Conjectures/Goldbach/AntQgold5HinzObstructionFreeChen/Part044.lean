import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part043
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part013
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part018
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part020

section
namespace GoldbachDot.HinzPerronRightTail
open Complex Set MeasureTheory HinzPerronRectangle HinzRieszPerronKernel
open scoped Interval

noncomputable def decay (t : ℝ) : ℝ := (1+t^2)⁻¹

theorem decay_right_tail {T : ℝ} (hT : 0<T) :
    (∫ t in Ioi T,decay t)≤T⁻¹ := by
  have hI : IntegrableOn (fun t : ℝ=>t^(-2:ℝ)) (Ioi T) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hT
  have he : (∫ t in Ioi T,t^(-2:ℝ))=T⁻¹ := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) hT]
    norm_num
    rw [Real.rpow_neg_one] <;> ring
  rw [←he]
  refine setIntegral_mono_on integrable_inv_one_add_sq.integrableOn hI measurableSet_Ioi ?_
  intro t ht
  have ht' : 0<t := hT.trans (show T<t from ht)
  unfold decay
  rw [show (-2:ℝ)= -(2:ℝ) by ring,Real.rpow_neg ht'.le,
    show (2:ℝ)=((2:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  simpa only [one_div] using one_div_le_one_div_of_le (sq_pos_of_pos ht') (by linarith : t^2≤1+t^2)

theorem decay_outer_tail {T : ℝ} (hT : 0<T) :
    (∫ t in (Ioc (-T) T)ᶜ,decay t)≤2/T := by
  have hI : Integrable decay := integrable_inv_one_add_sq
  have hd : Disjoint (Iic (-T)) (Ioi T) := by
    refine disjoint_left.mpr (fun t ht h => ?_)
    have h₁ : t≤ -T := ht
    have h₂ : T<t := h
    linarith
  rw [compl_Ioc,setIntegral_union hd measurableSet_Ioi hI.integrableOn hI.integrableOn,
    ←integral_comp_neg_Ioi T decay]
  have h : (fun y=>decay (-y))=decay := by funext t; simp [decay]
  rw [h]
  have hh := decay_right_tail hT
  rw [div_eq_mul_inv]
  linarith

 

theorem truncation_error {f : ℝ→ℂ} {T M : ℝ} (hT : 0<T) (hM : 0≤M)
    (hf : AEStronglyMeasurable f) (hF : ∀ y,‖f y‖≤M*decay y) :
    ‖(∫ y : ℝ,f y)-(∫ y in -T..T,f y)‖≤2*M/T := by
  have hI : Integrable f :=
    (integrable_inv_one_add_sq.const_mul M).mono' hf (ae_of_all _ hF)
  rw [intervalIntegral.integral_of_le (by linarith : -T≤T),←setIntegral_compl measurableSet_Ioc hI]
  have hi : IntegrableOn (fun y=>M*decay y) (Ioc (-T) T)ᶜ :=
    (integrable_inv_one_add_sq.const_mul M).integrableOn
  have hh := norm_integral_le_of_norm_le hi (ae_of_all _ hF)
  rw [integral_const_mul] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left (decay_outer_tail hT) hM).trans_eq (by ring))

end GoldbachDot.HinzPerronRightTail

end

section
namespace GoldbachDot.HinzPerronSmoothedBound
open Complex Set Filter MeasureTheory HinzRieszPerronKernel
open HinzRieszPerronSeries HinzPerronRectangle HinzPerronRightTail
open scoped Topology Interval

 

theorem smoothed_bound_of_rectangle {a : ℕ→ℂ} {G : ℂ→ℂ} {X b c T M : ℝ}
    (hX : 1≤X) (hb : (1/2:ℝ)≤b) (hc : 1≤c) (hbc : b≤c)
    (hT : 0<T) (hM : 0≤M)
    (hf : DifferentiableOn ℂ (weighted X G) (box b c T))
    (hG : ∀ z∈box b c T,‖G z‖≤M)
    (hAgree : ∀ y∈Icc (-T) T,G ((c:ℂ)+(y:ℂ)*I)=LSeries a ((c:ℂ)+(y:ℂ)*I))
    (ha : LSeriesSummable a (c:ℂ)) (ha0 : a 0=0) :
    ‖∑' n : ℕ,a n*rieszCut ((n:ℝ)/X)‖≤
      (4*M*X^b*kernelMass+8*M*X^c*(c-b)/(1+T^2)+
        2*(X^c*(∑' n : ℕ,‖LSeries.term a (c:ℂ) n‖))/T)/(2*Real.pi) := by
  let F := fun y : ℝ=>weighted X (LSeries a) ((c:ℂ)+(y:ℂ)*I)
  let A := ∑' n : ℕ,‖LSeries.term a (c:ℂ) n‖
  have hA : 0≤A := tsum_nonneg fun _=>norm_nonneg _
  have hEq (y : ℝ) : F y = ∑' n : ℕ,atom a c X n y := by
    let s := (c:ℂ)+(y:ℂ)*I
    change (X:ℂ)^s*rieszKernel s*(∑' n,LSeries.term a s n) =
      ∑' n,(X:ℂ)^s*rieszKernel s*LSeries.term a s n
    rw [tsum_mul_left]
  have hFmeas : AEStronglyMeasurable F := by
    rw [show F=(fun y=>∑' n : ℕ,atom a c X n y) from funext hEq]
    apply Measurable.aestronglyMeasurable
    apply Measurable.tsum
    intro n
    unfold atom LSeries.term rieszKernel
    split_ifs with he
    · simp
    · fun_prop
  have hF (y : ℝ) : ‖F y‖≤(X^c*A)*decay y := by
    rw [hEq]
    have hs : Summable (fun n=>‖LSeries.term a (c:ℂ) n‖) := summable_norm_iff.mpr ha
    have hdom (n : ℕ) : ‖atom a c X n y‖≤(X^c*decay y)*‖LSeries.term a (c:ℂ) n‖ := by
      exact (atom_norm_le hc (zero_lt_one.trans_le hX) a n y).trans_eq
        (by unfold decay; ring)
    have hsum : Summable (fun n=>‖atom a c X n y‖) :=
      Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hdom (hs.mul_left _)
    exact (norm_tsum_le_tsum_norm hsum).trans ((hsum.tsum_le_tsum hdom (hs.mul_left _)).trans_eq (by
      rw [tsum_mul_left]
      change X^c*decay y*A=_
      ring))
  have htr := truncation_error hT (show 0≤X^c*A by positivity) hFmeas hF
  have he : (∫ y in -T..T,F y)=vertical (weighted X G) c T := by
    unfold vertical
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le (by linarith : -T≤T)] at hy
    dsimp only [F,weighted]
    rw [hAgree y hy]
  have hBd := shift_riesz_rectangle hX hb hbc hT.le hM hf hG
  have hfull : ‖∫ y,F y‖≤
      4*M*X^b*kernelMass+8*M*X^c*(c-b)/(1+T^2)+2*(X^c*A)/T := by
    rw [he] at htr
    rw [show (∫ y,F y)=(∫ y,F y)-vertical (weighted X G) c T+vertical (weighted X G) c T by ring]
    exact (norm_add_le _ _).trans ((add_le_add htr hBd).trans_eq (by ring))
  rw [←riesz_perron_series hc (zero_lt_one.trans_le hX) ha ha0,norm_smul]
  rw [Real.norm_of_nonneg (by positivity : 0≤1/(2*Real.pi))]
  change (1/(2*Real.pi))*‖∫ y,F y‖≤_
  exact (mul_le_mul_of_nonneg_left hfull (by positivity)).trans_eq (by ring)

end GoldbachDot.HinzPerronSmoothedBound

end

section
namespace GoldbachDot.HinzPerronCutoffAlgebra
open HinzPerronRectangle

theorem cutoff_powers {X k : ℝ} (hX : 0<X) (hL : 1≤Real.log X) :
    X^(1-k/Real.sqrt (Real.log X)) = X*Real.exp (-k*Real.sqrt (Real.log X)) ∧
    X^(1+1/Real.log X) = X*Real.exp 1 := by
  let L := Real.log X
  let S := Real.sqrt L
  have hL0 : 0<L := by dsimp [L]; linarith
  have hS : 0<S := Real.sqrt_pos.mpr hL0
  have hS2 : S^2=L := Real.sq_sqrt hL0.le
  have he : L*(-k/S) = -k*S := by rw [←hS2]; field_simp [hS.ne'] <;> ring
  have hf : L*(1/L)=1 := by field_simp [hL0.ne']
  change X^(1-k/S)=_ ∧ X^(1+1/L)=_
  constructor
  · rw [sub_eq_add_neg,←neg_div,Real.rpow_add hX,Real.rpow_one,Real.rpow_def_of_pos hX]
    rw [show Real.log X*(-k/S) = -k*S from he]
  · rw [Real.rpow_add hX,Real.rpow_one,Real.rpow_def_of_pos hX]
    rw [show Real.log X*(1/L) = 1 from hf]

theorem cutoff_error {X k K E : ℝ}
    (hX : 0<X) (hL : 1≤Real.log X) (hk : 0≤k) (hk' : k≤1/8) (hK : 0≤K) (hE : 0≤E) :
    let L := Real.log X
    let S := Real.sqrt L
    let b := 1-k/S
    let c := 1+1/L
    let T := Real.exp S
    (4*(K*L)*X^b*kernelMass+8*(K*L)*X^c*(c-b)/(1+T^2)+
      2*(X^c*(L+E))/T)/(2*Real.pi) ≤
    ((4*K*kernelMass+16*K*Real.exp 1+2*Real.exp 1*(1+E))/(2*Real.pi))*
      (X*L*Real.exp (-k*S)) := by
  dsimp only
  let L := Real.log X
  let S := Real.sqrt L
  let T := Real.exp S
  let D := (1+1/L)-(1-k/S)
  let U := Real.exp (-k*S)
  have hL' : 1≤L := hL
  have hL0 : 0<L := by linarith
  have hS1 : 1≤S := Real.one_le_sqrt.mpr hL
  have hS : 0<S := by linarith
  have hT : 0<T := Real.exp_pos _
  have hT1 : 1≤T := Real.one_le_exp hS.le
  have hU : 0<U := Real.exp_pos _
  have hD : 0≤D := by unfold D; linarith [div_nonneg hk hS.le,one_div_nonneg.mpr hL0.le]
  have hD' : D≤2 := by
    unfold D
    have h1 : 1/L≤1 := (div_le_iff₀ hL0).mpr (by linarith)
    have h2 : k/S≤1 := (div_le_iff₀ hS).mpr (by linarith)
    linarith
  have hInv : 1/T≤U := by
    rw [one_div,show T⁻¹=Real.exp (-S) from (Real.exp_neg S).symm]
    exact Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg (show 0≤1-k by linarith) hS.le])
  have hHor : D/(1+T^2)≤2*U := by
    calc
      _ ≤ 2/(1+T^2) := div_le_div_of_nonneg_right hD' (by positivity)
      _ ≤ 2/T := div_le_div_of_nonneg_left (by norm_num) hT
        (by nlinarith only [mul_nonneg (sub_nonneg.mpr hT1) hT.le])
      _ ≤ _ := by exact (mul_one_div (2:ℝ) T).symm.le.trans (mul_le_mul_of_nonneg_left hInv (by norm_num))
  have hLE : L+E≤L*(1+E) := by nlinarith only [mul_nonneg (sub_nonneg.mpr hL') hE]
  obtain ⟨hb,hc⟩ := cutoff_powers (k:=k) hX hL
  rw [hb,hc]
  change (4*(K*L)*(X*U)*kernelMass+8*(K*L)*(X*Real.exp 1)*D/(1+T^2)+
      2*(X*Real.exp 1*(L+E))/T)/_≤_
  have hm1 := mul_le_mul_of_nonneg_left hHor (show 0≤8*(K*L)*(X*Real.exp 1) by positivity)
  have hm2 := mul_le_mul hLE hInv (by positivity : 0≤1/T) (by positivity : 0≤L*(1+E))
  have hm3 := mul_le_mul_of_nonneg_left hm2 (show 0≤2*(X*Real.exp 1) by positivity)
  have hx1 : 8*(K*L)*(X*Real.exp 1)*D/(1+T^2)≤16*K*Real.exp 1*(X*L*U) := by
    calc
      _ = 8*(K*L)*(X*Real.exp 1)*(D/(1+T^2)) := by ring
      _ ≤ _ := hm1
      _ = _ := by ring
  have hx2 : 2*(X*Real.exp 1*(L+E))/T≤2*Real.exp 1*(1+E)*(X*L*U) := by
    calc
      _ = 2*(X*Real.exp 1)*((L+E)*(1/T)) := by ring
      _ ≤ _ := hm3
      _ = _ := by ring
  calc
    _ ≤ ((4*K*kernelMass+16*K*Real.exp 1+2*Real.exp 1*(1+E))*(X*L*U))/(2*Real.pi) :=
      div_le_div_of_nonneg_right (by linarith only [hx1,hx2]) (by positivity)
    _ = _ := by ring

end GoldbachDot.HinzPerronCutoffAlgebra

end

section
namespace GoldbachDot.HinzFiniteSlope
open Complex Set Filter HinzGoldenEuler HinzGoldenSlope HinzGoldenEulerBoundary
open HinzMitsuiFiniteEuler HinzEulerDerivative HinzEulerSlopePositivity HinzEulerPositivity HinzEulerLower
open HinzVaughan
open scoped Classical NumberField Topology
noncomputable section
local instance : Fact (¬ IsSquare (QuadraticAlgebra.discr (1 : ℚ) 1)) :=
  ⟨fun h => HinzBridge.discr_not_square (Rat.isSquare_intCast_iff.mp (by convert h using 1; norm_num
    [QuadraticAlgebra.discr_def]))⟩
local instance : NumberField K where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance

noncomputable def idealL (w : Ideal GI → ℂ) (z : ℂ) : ℂ :=
  ∑' J : Ideal GI, w J * (Ideal.absNorm J:ℂ)^(-z)

theorem weight_logEuler_eq {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (w : Ideal GI → ℂ) (hm : ∀ I J, w (I*J)=w I*w J) (h1 : w ⊤=1) (h0 : w ⊥=0)
    (hw : ∀ I, ‖w I‖≤1) {z : ℂ} (hz : 1<z.re) :
    idealL w z = exp (∑' p : PS, localLog (N p) (w (toGoldenIdeals p.asIdeal)) z) := by
  obtain ⟨hp,_⟩ := weightedTransport w hm h1 h0 hw z hz
  have hu (p : PS) : localPower (N p) (w (toGoldenIdeals p.asIdeal)) z =
      w (toGoldenIdeals p.asIdeal) * (Ideal.absNorm p.asIdeal:ℂ)^(-z) := by
    have hp0 : 0<N p := by linarith [N_ge_two p]
    have hc : (N p:ℂ)≠0 := by exact_mod_cast hp0.ne'
    change w (toGoldenIdeals p.asIdeal) * exp (-z*(Real.log (N p):ℂ)) =
      w (toGoldenIdeals p.asIdeal) * (N p:ℂ)^(-z)
    rw [Complex.cpow_def_of_ne_zero hc,← Complex.ofReal_log hp0.le,mul_comm (-z)]
  have hp' : HasProd (fun p : PS => (1-localPower (N p) (w (toGoldenIdeals p.asIdeal)) z)⁻¹)
      (idealL w z) := hp.congr_fun (fun p => congrArg (fun x : ℂ => (1-x)⁻¹) (hu p))
  have hpow : Summable (fun p : PS => ‖localPower (N p) (w (toGoldenIdeals p.asIdeal)) z‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (N_summable ht hn hr z.re hz)
    intro p
    have hx : 0<N p := by linarith [N_ge_two p]
    rw [norm_localPower hx]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hx.le _) (hw _)
  exact (factorL_eq_of_hasProd _ hpow.of_norm (fun p =>
    (localPower_small (N_ge_two p) (hw _) hz.le).trans_lt (by norm_num)) hp').symm

theorem weight_euler_lower {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (w : Ideal GI → ℂ) (hm : ∀ I J, w (I*J)=w I*w J) (h1 : w ⊤=1) (h0 : w ⊥=0)
    (hw : ∀ I, ‖w I‖≤1) {z : ℂ} (hz : 1<z.re) :
    Real.exp (-(∑' p : PS,(N p)^(-z.re))) ≤ ‖idealL w z‖ := by
  rw [weight_logEuler_eq ht hn hr w hm h1 h0 hw hz]
  let u (p : PS) := localPower (N p) (w (toGoldenIdeals p.asIdeal)) z
  have huv (p : PS) : ‖u p‖ ≤ (N p)^(-z.re) := by
    rw [show u p=localPower (N p) (w (toGoldenIdeals p.asIdeal)) z from rfl,
      norm_localPower (by linarith [N_ge_two p])]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (by linarith [N_ge_two p]) _) (hw _)
  have hN := N_summable ht hn hr z.re hz
  have hsum : Summable (fun p : PS => ‖u p‖) := hN.of_nonneg_of_le (fun _ => norm_nonneg _) huv
  have h := euler_norm_lower u hsum (fun p =>
    (localPower_small (N_ge_two p) (hw _) hz.le).trans_lt (by norm_num))
  exact (Real.exp_le_exp.mpr (neg_le_neg (hsum.tsum_le_tsum huv hN))).trans h

theorem weight_logderiv_sign {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (w : Ideal GI → ℂ) (hm : ∀ I J, w (I*J)=w I*w J) (h1 : w ⊤=1) (h0 : w ⊥=0)
    (hw : ∀ I, ‖w I‖≤1) {x : ℝ} (hx : 1<x) (y : ℝ) :
    3*(logDeriv (angularL ht hn hr 0) (x:ℂ)).re +
      4*(logDeriv (idealL w) ((x:ℂ)+I*(y:ℂ))).re +
      (logDeriv (idealL (fun J => (w J)^2)) ((x:ℂ)+2*I*(y:ℂ))).re ≤ 0 := by
  let V (p : PS) := w (toGoldenIdeals p.asIdeal)
  have hopen : IsOpen {z : ℂ | 1<z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hsq (I J) : (w (I*J))^2=(w I)^2*(w J)^2 := by rw [hm,mul_pow]
  have hsq1 : (w ⊤)^2=1 := by rw [h1,one_pow]
  have hsq0 : (w ⊥)^2=0 := by rw [h0,zero_pow (by decide)]
  have hsqnorm J : ‖(w J)^2‖≤1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hw J)
  have he0 : logDeriv (angularL ht hn hr 0) (x:ℂ) =
      logDeriv (fun s => exp (∑' p : PS, localLog (N p) 1 s)) (x:ℂ) := by
    apply Filter.EventuallyEq.eq_of_nhds
    apply logDeriv_congr_nhds
    have hx' : (x:ℂ) ∈ {z : ℂ | 1<z.re} := by simpa using hx
    filter_upwards [hopen.mem_nhds hx'] with z hz
    rw [angularL_logEuler_eq ht hn hr 0 hz]
    have h (p : PS) : W ht hn hr 0 p=1 := mode_zero ht hn hr (hj p)
    simp only [h]
  have he1 : logDeriv (idealL w) ((x:ℂ)+I*(y:ℂ)) =
      logDeriv (fun s => exp (∑' p : PS, localLog (N p) (V p) s)) ((x:ℂ)+I*(y:ℂ)) := by
    apply Filter.EventuallyEq.eq_of_nhds
    apply logDeriv_congr_nhds
    have hx' : (x:ℂ)+I*(y:ℂ) ∈ {z : ℂ | 1<z.re} := by simpa [Complex.mul_re] using hx
    filter_upwards [hopen.mem_nhds hx'] with z hz
    exact weight_logEuler_eq ht hn hr w hm h1 h0 hw hz
  have he2 : logDeriv (idealL (fun J => (w J)^2)) ((x:ℂ)+2*I*(y:ℂ)) =
      logDeriv (fun s => exp (∑' p : PS, localLog (N p) ((V p)^2) s)) ((x:ℂ)+2*I*(y:ℂ)) := by
    apply Filter.EventuallyEq.eq_of_nhds
    apply logDeriv_congr_nhds
    have hx' : (x:ℂ)+2*I*(y:ℂ) ∈ {z : ℂ | 1<z.re} := by simpa [Complex.mul_re] using hx
    filter_upwards [hopen.mem_nhds hx'] with z hz
    exact weight_logEuler_eq ht hn hr (fun J => (w J)^2) hsq hsq1 hsq0 hsqnorm hz
  rw [he0,he1,he2]
  exact real_logderiv_three_four_one N V N_ge_two (fun p => hw _) (N_summable ht hn hr) hx y

end
end GoldbachDot.HinzFiniteSlope

end

section
namespace GoldbachDot.HinzMitsuiPerronSlope
open Complex Metric Set MeromorphicOn HinzGoodCircle HinzLocalZeroSum
open scoped Classical BigOperators

set_option maxHeartbeats 1200000 in
noncomputable def slopeConstant (η : ℝ) : ℝ :=
  2000 + (14+η⁻¹) / Real.log (14/13)

set_option maxHeartbeats 1200000 in
theorem slopeConstant_pos {η : ℝ} (hη : 0<η) : 0<slopeConstant η := by
  have z : 0<Real.log (14/13:ℝ) := Real.log_pos (by norm_num)
  unfold slopeConstant
  positivity

 


set_option maxHeartbeats 1200000 in
theorem disk_logderiv_abs {f : ℂ→ℂ} {B η : ℝ} {z : ℂ}
    (hB : 1≤B) (hη : 0<η) (hf : AnalyticOnNhd ℂ f (closedBall 0 (7/5)))
    (hbound : ∀ w∈closedBall (0:ℂ) (7/5), ‖f w‖≤B)
    (h0 : f 0≠0) (hz : ‖z‖≤9/8) (hz0 : f z≠0)
    (hgap : ∀ a∈ball (0:ℂ) (13/10), f a=0 → η≤‖z-a‖) :
    ‖logDeriv f z‖ ≤ slopeConstant η*(Real.log (B/‖f 0‖)+1) := by
  obtain ⟨R,hRl,hRu,hn⟩ := exists_radius_avoiding_zeros (a:=6/5) (b:=13/10)
    (by norm_num) (by norm_num) (by norm_num) hf h0
  have hRR : R<(7/5:ℝ) := by linarith
  have hR : 0<R := by linarith
  obtain ⟨S,hs,he⟩ := local_log_deriv_decomposition (r:=9/8) (R:=R) (R':=7/5)
    (by norm_num) (by linarith) hRR hB hf hbound h0 hn
  let d := divisor f (ball (0:ℂ) R)
  let d₁ := divisor f (closedBall (0:ℂ) R)
  let L := Real.log (B/‖f 0‖)
  have hL : 0≤L := Real.log_nonneg ((le_div_iff₀ (norm_pos_iff.mpr h0)).mpr
    (by simpa using hbound 0 (mem_closedBall_self (by norm_num))))
  have hfR := hf.mono (closedBall_subset_closedBall hRR.le)
  have hfD := hfR.mono ball_subset_closedBall
  have hN (a : ℂ) : 0≤d a := hfD.divisor_nonneg a
  have hcount₁ : (∑ᶠ a : ℂ,(d₁ a:ℝ))≤L/Real.log ((7/5)/R) := by
    have hj := AnalyticOnNhd.sum_divisor_le (r:=R) (R:=7/5) (M:=B) (f:=f) (c:=0)
      (by rwa [abs_of_pos hR]) (by rwa [abs_of_pos hR,abs_of_pos (by norm_num : (0:ℝ)<7/5)]) hB
      (by simpa only [abs_of_pos (by norm_num : (0:ℝ)<7/5)] using hf) h0
      (fun w hw=>hbound w (sphere_subset_closedBall (by simpa only [abs_of_pos (by norm_num : (0:ℝ)<7/5)] using hw)))
    have hfin : d₁.support.Finite := d₁.finiteSupport (isCompact_closedBall _ _)
    have heq : (∑ᶠ a : ℂ,(d₁ a:ℝ))=((∑ᶠ a,d₁ a:ℤ):ℝ) :=
      (map_finsum (Int.castRingHom ℝ) hfin).symm
    rw [abs_of_pos hR] at hj
    rw [heq]
    exact hj
  have hpoint (a : ℂ) : (d a:ℝ)≤(d₁ a:ℝ) := by
    by_cases ha : a∈ball (0:ℂ) R
    · have hh : d a=d₁ a := by
        unfold d d₁
        rw [divisor_apply hfD.meromorphicOn ha,divisor_apply hfR.meromorphicOn (ball_subset_closedBall ha)]
      rw [hh]
    · have he : d a=0 := Function.locallyFinsuppWithin.apply_eq_zero_of_notMem d ha
      rw [he]
      exact_mod_cast hfR.divisor_nonneg a
  have hsumEq : (∑ a∈S,(d a:ℝ))=∑ᶠ a : ℂ,(d a:ℝ) := by
    symm
    apply finsum_eq_sum_of_support_subset
    intro a ha
    apply (hs a).mpr
    simpa only [Function.mem_support,Int.cast_ne_zero] using ha
  have hfin : d₁.support.Finite := d₁.finiteSupport (isCompact_closedBall _ _)
  have hfin' : (Function.support (fun a : ℂ=>(d a:ℝ))).Finite := by
    apply S.finite_toSet.subset
    intro a ha
    exact (hs a).mpr (by simpa only [Function.mem_support,Int.cast_ne_zero] using ha)
  have HJ : 0<Real.log (14/13:ℝ) := Real.log_pos (by norm_num)
  have hJ : Real.log (14/13:ℝ)≤Real.log ((7/5)/R) := by
    apply Real.log_le_log (by norm_num)
    apply (le_div_iff₀ hR).mpr
    linarith
  have hcount : (∑ a∈S,(d a:ℝ))≤L/Real.log (14/13:ℝ) := by
    rw [hsumEq]
    exact (finsum_le_finsum hfin' (hfin.subset (by simp)) hpoint).trans
      (hcount₁.trans (div_le_div_of_nonneg_left hL HJ hJ))
  have hA (a : ℂ) (ha : a∈S) : a∈ball (0:ℂ) R :=
    d.supportWithinDomain ((hs a).mp ha)
  have hza (a : ℂ) (ha : a∈S) : f a=0 := by
    by_contra! H
    have hnF := (hfD a (hA a ha)).meromorphicNFAt
    have heq := hnF.meromorphicOrderAt_eq_zero_iff.mpr H
    exact (hs a).mp ha (by
      rw [divisor_apply hfD.meromorphicOn (hA a ha),heq]; simp)
  have hsum : ‖∑ a ∈ S,(d a:ℂ)*(z-a)⁻¹‖≤(L/Real.log (14/13:ℝ))/η := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ a∈S,(d a:ℝ)*η⁻¹ := by
        apply Finset.sum_le_sum
        intro a ha
        have hdist := hgap a (ball_subset_ball hRu.le (hA a ha)) (hza a ha)
        have hdn : (0:ℝ)≤d a := by exact_mod_cast hN a
        have hnorm : ‖(d a:ℂ)‖=(d a:ℝ) := by
          rw [←Complex.ofReal_intCast,Complex.norm_of_nonneg hdn]
        rw [norm_mul,hnorm,norm_inv]
        exact mul_le_mul_of_nonneg_left ((inv_le_inv₀ (hη.trans_le hdist) hη).mpr hdist) hdn
      _ ≤ _ := by
        rw [←Finset.sum_mul,←div_eq_mul_inv]
        exact div_le_div_of_nonneg_right hcount hη.le
  have hres := he z hz hz0
  have hΔ : (3/40:ℝ)≤R-9/8 := by linarith
  have hΔ2 : (3/40:ℝ)^2≤(R-9/8)^2 := pow_le_pow_left₀ (by norm_num) hΔ _
  have he1 : 8*(L+1)*R/(R-9/8)^2≤2000*(L+1) := calc
    _ ≤ 8*(L+1)*(13/10)/(3/40:ℝ)^2 :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hRu.le (by positivity)) (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by norm_num) hΔ2)
    _ = (16640/9:ℝ)*(L+1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by linarith)
  have he2 : (L/Real.log ((7/5)/R))/(R-9/8)≤14*(L/Real.log (14/13:ℝ)) := by
    have h := div_le_div_of_nonneg_left hL HJ hJ
    have h' := (div_le_div_of_nonneg_right h (by linarith : 0≤R-9/8)).trans
      (div_le_div_of_nonneg_left (by positivity : 0≤L/Real.log (14/13:ℝ)) (by norm_num) hΔ)
    refine h'.trans ?_
    nlinarith only [show 0≤L/Real.log (14/13:ℝ) by positivity]
  have htr : logDeriv f z =
      (logDeriv f z - ∑ a∈S,(d a:ℂ)*(z-a)⁻¹)+(∑ a∈S,(d a:ℂ)*(z-a)⁻¹) := by ring
  calc
    _ ≤ ‖logDeriv f z - ∑ a∈S,(d a:ℂ)*(z-a)⁻¹‖ + ‖∑ a∈S,(d a:ℂ)*(z-a)⁻¹‖ := by
      nth_rw 1 [htr]
      exact norm_add_le _ _
    _ ≤ (2000*(L+1)+14*(L/Real.log (14/13:ℝ)))+(L/Real.log (14/13:ℝ))/η :=
      ( add_le_add (hres.trans (add_le_add he1 he2)) hsum)
    _ ≤ _ := by
      unfold slopeConstant
      change _≤(2000+(14+η⁻¹)/Real.log (14/13:ℝ))*(L+1)
      let J := (14+η⁻¹)/Real.log (14/13:ℝ)
      have hh : 0≤J := by unfold J; positivity
      calc
        _ = 2000*(L+1)+J*L := by unfold J; ring
        _ ≤ 2000*(L+1)+J*(L+1) := add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith) hh)
        _ = _ := by unfold J; ring

end GoldbachDot.HinzMitsuiPerronSlope

end
