import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part042
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part068
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part061
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part067
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part007
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part041

section
namespace GoldbachDot.HinzDirectErrorsAsymptotic
open Filter Asymptotics HinzVaughan HinzDivisorMoment GoldenTypeI GoldenDirectSieve
open HinzDirectEligibleBox HinzSwitch
open scoped Topology

theorem switch_third_error_tends_zero :
    Tendsto (fun x : ℝ => (Real.log x)^2/x * x^(1-paperThirdSlack x/4)) atTop (𝓝 0) := by
  have hL : Tendsto (fun x : ℝ => Real.sqrt (Real.log x)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
  have hE := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (4:ℝ) (1/4:ℝ) (by norm_num)).comp hL
  refine hE.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  have hx₀ := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  have hS := Real.sqrt_pos.mpr hl
  have he : x^(1-paperThirdSlack x/4) =
      x * Real.exp (-(1/4:ℝ)*Real.sqrt (Real.log x)) := by
    rw [Real.rpow_sub hx₀,Real.rpow_one,Real.rpow_def_of_pos hx₀]
    unfold paperThirdSlack
    rw [div_eq_mul_inv,←Real.exp_neg]
    congr 2
    field_simp [hS.ne']
    nlinarith [Real.sq_sqrt hl.le]
  change (Real.sqrt (Real.log x))^(4:ℝ)*Real.exp (-(1/4:ℝ)*Real.sqrt (Real.log x)) =
    (Real.log x)^2/x*x^(1-paperThirdSlack x/4)
  rw [he]
  have hn : (Real.sqrt (Real.log x))^(4:ℝ)=(Real.log x)^2 := by
    rw [show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    nlinarith [congrArg (fun u:ℝ=>u^2) (Real.sq_sqrt hl.le)]
  rw [hn]
  field_simp

theorem log_pow_mul_x_rpow_tends_zero (k : ℕ) {a : ℝ} (ha : a<1) :
    Tendsto (fun x : ℝ => (1+Real.log x)^k/x * x^a) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k:ℝ) (1-a) (sub_pos.mpr ha)).comp
    (show Tendsto (fun x : ℝ => 1+Real.log x) atTop atTop from tendsto_const_nhds.add_atTop Real.tendsto_log_atTop)
  have h' := h.const_mul (Real.exp (1-a))
  simp only [mul_zero] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  have hx₀ := zero_lt_one.trans hx
  change Real.exp (1-a)*((1+Real.log x)^((k:ℕ):ℝ)*Real.exp (-(1-a)*(1+Real.log x))) =
    (1+Real.log x)^k/x*x^a
  rw [Real.rpow_natCast,show (1+Real.log x)^k/x*x^a=(1+Real.log x)^k*(x^a/x^((1:ℝ))) by rw [Real.rpow_one]; ring,
    ←Real.rpow_sub hx₀,Real.rpow_def_of_pos hx₀]
  rw [show Real.exp (1-a)*((1+Real.log x)^k*Real.exp (-(1-a)*(1+Real.log x))) =
    (1+Real.log x)^k*(Real.exp (1-a)*Real.exp (-(1-a)*(1+Real.log x))) by ring,←Real.exp_add]
  congr 2
  ring

end GoldbachDot.HinzDirectErrorsAsymptotic

end

section
namespace GoldbachDot.HinzPerronBoxCoordinates
open Filter Asymptotics
open scoped Topology

theorem eventual_sqrt_polylog_budget (m C : ℕ) :
    ∀ᶠ x : ℝ in atTop, (1+Real.log x)^m*Real.sqrt x≤x/(1+Real.log x)^C := by
  have h := HinzDirectErrorsAsymptotic.log_pow_mul_x_rpow_tends_zero (m+C) (by norm_num : (1/2:ℝ)<1)
  have ht := h.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1))
  filter_upwards [ht,eventually_ge_atTop (1:ℝ)] with x h0 hx
  have hx0 : 0<x := zero_lt_one.trans_le hx
  have hL : 1≤1+Real.log x := by linarith [Real.log_nonneg hx]
  have hL0 : 0<1+Real.log x := zero_lt_one.trans_le hL
  rw [←Real.sqrt_eq_rpow,pow_add] at h0
  apply (le_div_iff₀ (pow_pos hL0 C)).mpr
  have he := (div_lt_iff₀ hx0).mp (show
    ((1+Real.log x)^m*Real.sqrt x*((1+Real.log x)^C))/x<1 from by
      convert h0 using 1
      ring)
  linarith

theorem eventual_exp_polylog_budget (m C : ℕ) {k : ℝ} (hk : 0<k) :
    ∀ᶠ x : ℝ in atTop,
      (1+Real.log x)^m*Real.exp (-(k/2)*Real.sqrt (1+Real.log x))≤1/(1+Real.log x)^C := by
  have h := HinzMitsuiPerronSlope.polylog_stretched_exp_tends_zero (m+C:ℕ) (show 0<k/2 by positivity)
  have hh := h.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<1))
  have hoff : Tendsto (fun x:ℝ=>Real.exp (1+Real.log x)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_const_nhds.add_atTop Real.tendsto_log_atTop)
  have hev := hoff.eventually hh
  filter_upwards [hev,eventually_ge_atTop (1:ℝ)] with x h0 hx
  have hL : 1≤1+Real.log x := by linarith [Real.log_nonneg hx]
  have hL0 := zero_lt_one.trans_le hL
  apply (le_div_iff₀ (pow_pos hL0 C)).mpr
  have he : (1+Real.log x)^(m+C)*Real.exp (-(k/2)*Real.sqrt (1+Real.log x))<1 := by
    simpa only [Function.comp_apply,Real.log_exp,←Nat.cast_add,Real.rpow_natCast] using h0
  rw [pow_add] at he
  nlinarith only [he]

end GoldbachDot.HinzPerronBoxCoordinates

end

section
namespace GoldbachDot.HinzPerronBoxCoordinates

 

theorem box_budget_envelope {x X Y L P a d c M N S u v : ℝ}
    (hx : 0≤x) (hX : 1≤X) (hXx : X≤x) (hY : 1≤Y) (hYX : Y≤X)
    (hL : 1≤L) (hP : 1≤P) (ha : 0≤a) (hd : 0≤d) (hc : 0≤c)
    (hM : 0≤M) (hM' : M≤2*P^2) (hN : 0≤N) (hN' : N≤2*P^8)
    (hS : 0≤S) (hS' : S≤12/P^2) (hu : 0≤u) (hv : u≤v)
    (hlog : Real.log X≤L) (hcut : Y≤x/P) :
    (d*Y+17*Real.sqrt Y)*((1+Real.log X*a)*Real.log Y)+
      (2+Real.log (X/Y)*a)*
        (M*(N*(c*(X*Real.log X*u))+(68*S+272)*(Real.sqrt X*Real.log X))+
          d*Real.log X*(S+(1/P)*a+3*(1/P))*(X-Y)) ≤
      (d+17)*(1+a)*(x*L^2/P)+
        (2+a)*(4*c*(P^10*x*L^2*v)+2176*(P^2*Real.sqrt x*L^2)+
          d*(15+a)*(x*L^2/P)) := by
  have hP0 : 0<P := by linarith
  have hP2 : 1≤P^2 := one_le_pow₀ hP
  have hPL : 12/P^2≤12/P := div_le_div_of_nonneg_left (by norm_num) hP0 (by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hP) hP0.le])
  have hP12 : 12/P^2≤12 := (div_le_iff₀ (by positivity : 0<P^2)).mpr (by linarith)
  have hS12 := hS'.trans hP12
  have hS15 : S+(1/P)*a+3*(1/P)≤(15+a)/P := by
    have h := hS'.trans hPL
    calc
      _ ≤ 12/P+(1/P)*a+3*(1/P) := by linarith
      _ = _ := by ring
  have hYlog : Real.log Y≤L :=
    (Real.log_le_log (zero_lt_one.trans_le hY) hYX).trans hlog
  have hXlog : 0≤Real.log X := Real.log_nonneg hX
  have hYlog0 : 0≤Real.log Y := Real.log_nonneg hY
  have hYsq : Real.sqrt Y≤Y := (Real.sqrt_le_iff).mpr ⟨(zero_le_one.trans hY),by nlinarith [mul_nonneg (sub_nonneg.mpr hY) (zero_le_one.trans hY)]⟩
  have hXsq := Real.sqrt_le_sqrt hXx
  have hX0 := zero_le_one.trans hX
  have hY0 := zero_le_one.trans hY
  have hDiff : 0≤X-Y := sub_nonneg.mpr hYX
  have hDiffx : X-Y≤x := (sub_le_self _ hY0).trans hXx
  have hRatio : Real.log (X/Y)≤L := (Real.log_le_log (div_pos (zero_lt_one.trans_le hX)
    (zero_lt_one.trans_le hY)) ((div_le_iff₀ (zero_lt_one.trans_le hY)).mpr
      (le_mul_of_one_le_right hX0 hY))).trans hlog
  have hW : 0≤2+Real.log (X/Y)*a := by
    have hz := Real.log_nonneg ((le_div_iff₀ (zero_lt_one.trans_le hY)).mpr (by simpa using hYX))
    positivity
  have hW' : 2+Real.log (X/Y)*a≤(2+a)*L := by
    have q := mul_le_mul_of_nonneg_right hRatio ha
    linarith only [q,hL]
  have hBound1 : d*Y+17*Real.sqrt Y≤(d+17)*(x/P) := by
    calc
      _ ≤ (d+17)*Y := by linarith only [hYsq]
      _ ≤ _ := mul_le_mul_of_nonneg_left hcut (by positivity)
  have hBound2 : 1+Real.log X*a≤(1+a)*L := by
    have q := mul_le_mul_of_nonneg_right hlog ha
    linarith only [q,hL]
  have hLow : (d*Y+17*Real.sqrt Y)*((1+Real.log X*a)*Real.log Y) ≤
      (d+17)*(1+a)*(x*L^2/P) := by
    calc
      _ ≤ ((d+17)*(x/P))*(((1+a)*L)*L) := by gcongr
      _ = _ := by ring
  have hDecay : N*(c*(X*Real.log X*u))≤(2*P^8)*(c*(x*L*v)) := by gcongr
  have hSqrt : (68*S+272)*(Real.sqrt X*Real.log X)≤1088*(Real.sqrt x*L) := by
    have hh : 68*S+272≤1088 := by linarith only [hS12]
    gcongr
  have hLast : d*Real.log X*(S+(1/P)*a+3*(1/P))*(X-Y)≤d*L*((15+a)/P)*x := by gcongr
  have hTot : M*(N*(c*(X*Real.log X*u))+(68*S+272)*(Real.sqrt X*Real.log X))+
      d*Real.log X*(S+(1/P)*a+3*(1/P))*(X-Y) ≤
      (2*P^2)*((2*P^8)*(c*(x*L*v))+1088*(Real.sqrt x*L))+d*L*((15+a)/P)*x := by gcongr
  have ht₀ : 0≤M*(N*(c*(X*Real.log X*u))+(68*S+272)*(Real.sqrt X*Real.log X))+
      d*Real.log X*(S+(1/P)*a+3*(1/P))*(X-Y) := by positivity
  exact (add_le_add hLow (mul_le_mul hW' hTot ht₀ (by positivity))).trans_eq (by ring)

end GoldbachDot.HinzPerronBoxCoordinates

end

section
namespace GoldbachDot.HinzPerronBoxCoordinates
open Complex Filter
open HinzVaughan HinzDivisorMoment HinzMitsuiAngle HinzMitsuiShifted HinzFejerArcTaper
  HinzMitsuiUnweightedSector HinzScalarPrimeInputs HinzMitsuiNormGrouping
open scoped Classical Topology

theorem golden_roots_unique {r s u v : ℝ} (h₁ : r+s=1) (h₂ : r*s= -1) (hr : 1<r)
    (h₃ : u+v=1) (h₄ : u*v= -1) (hu : 1<u) : r=u ∧ s=v := by
  have hr' : r*r=1+r := by linear_combination r*h₁-h₂
  have hu' : u*u=1+u := by linear_combination u*h₃-h₄
  have he : (r-u)*(r+u-1)=0 := by nlinarith only [hr',hu']
  have h := (mul_eq_zero.mp he).resolve_right (by linarith)
  exact ⟨sub_eq_zero.mp h,by linarith⟩

theorem log_div_power_budget {x L : ℝ} (hx : 0≤x) (hL : 1≤L) (m : ℕ) :
    x*L^2/L^(m+4)≤x/L^m := by
  have hL0 := zero_lt_one.trans_le hL
  have he : x*L^2/L^(m+4)=x/L^(m+2) := by
    rw [show m+4=(m+2)+2 by omega,pow_add]
    field_simp [hL0.ne']
  rw [he]
  exact div_le_div_of_nonneg_left hx (pow_pos hL0 _) (pow_le_pow_right₀ hL (by omega))

theorem nonprincipalPrimeSW_verified : NonprincipalPrimeSW := by
  intro b c
  let r0 := (1+Real.sqrt 5)/2
  let s0 := 1-r0
  have he5 : (Real.sqrt 5)^2=5 := Real.sq_sqrt (by norm_num)
  have htr : r0+s0=1 := by unfold s0; ring
  have hnm : r0*s0= -1 := by unfold s0; unfold r0; nlinarith
  have hr : 1<r0 := by
    unfold r0
    have h : 1<Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  let p := c+4
  let D := b+8*p+1
  let d := idealDensity r0 s0
  let a := (Real.log (r0^2))⁻¹
  obtain ⟨k,C,hk,hC,hbox⟩ := literal_nonprincipal_box_bound htr hnm hr (show 0≤(D:ℝ) by positivity)
  have ha : 0≤a := inv_nonneg.mpr (Real.log_nonneg (by nlinarith))
  have hd : 0≤d := by unfold d idealDensity; exact div_nonneg (Real.log_nonneg (by nlinarith)) (by linarith)
  let K := (d+17)*(1+a)+(2+a)*(4*C+2176+d*(15+a))
  have hK : 0<K := by unfold K; positivity
  let L (x : ℝ) := 1+Real.log x
  have hLogs := parent_logs_eventually p
  have hLbig : ∀ᶠ x : ℝ in atTop, 2*(4:ℝ)^D≤L x ∧ 4≤L x := by
    have he : Tendsto L atTop atTop := tendsto_const_nhds.add_atTop Real.tendsto_log_atTop
    exact (he.eventually (eventually_ge_atTop _)).and (he.eventually (eventually_ge_atTop _))
  have hExp := eventual_exp_polylog_budget (10*p+2) c hk
  have hSq := eventual_sqrt_polylog_budget (2*p+2) c
  have hev := hLogs.and (hLbig.and (hExp.and hSq))
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.1 hev
  refine ⟨K,max 1 X₀,hK,le_max_left _ _,?_⟩
  intro r s W H h₁ h₂ hr' hW hH hsize Q ψ hQ hNorm hNormBound hψ hprimitive z
  letI : Finite (GI ⧸ Q) := Nat.finite_of_card_ne_zero (by
    intro he
    unfold normI at hNorm
    rw [he] at hNorm
    norm_num at hNorm)
  obtain ⟨rfl,rfl⟩ := golden_roots_unique h₁ h₂ hr' htr hnm hr
  let x := W*H
  let X := clippedArea W H z
  let U := clipWidth W z.1
  let V := clipWidth H z.2
  let P := (L x)^p
  have hU0 : 0≤U := le_max_left _ _
  have hV0 : 0≤V := le_max_left _ _
  have hUX : U≤W := max_le hW.le (min_le_left _ _)
  have hVX : V≤H := max_le hH.le (min_le_left _ _)
  have hx1 : 1≤x := (le_max_left _ _).trans hsize
  have hx : 0<x := zero_lt_one.trans_le hx1
  have hX0 : 0≤X := mul_nonneg hU0 hV0
  have hXx : X≤x := mul_le_mul hUX hVX hV0 hW.le
  obtain ⟨⟨hL2,hLogs'⟩,⟨hLarge,hL4⟩,hExp',hSq'⟩ := hX₀ x ((le_max_right _ _).trans hsize)
  have hL1 : 1≤L x := by linarith
  have hL0 : 0<L x := by linarith
  have hP : 1≤P := one_le_pow₀ hL1
  have hP0 : 0<P := by linarith
  have hlog : Real.log X≤L x := by
    rcases eq_or_lt_of_le hX0 with he | he
    · rw [←he,Real.log_zero]; linarith
    · have hh := Real.log_le_log he hXx
      unfold L
      linarith
  have hInv : x*(L x)^2/P≤x/(L x)^c := log_div_power_budget hx.le hL1 c
  by_cases hSmall : X≤x/P
  · have hh := primeSum_small_clipped_bound htr hnm hr hW hH z ψ hL1 hlog
    refine hh.trans ?_
    change (d+17)*(1+a)*X*(L x)^2 ≤ K*x/(L x)^c
    have h₀ := mul_le_mul_of_nonneg_right hSmall (sq_nonneg (L x))
    have h₁ : (d+17)*(1+a)≤K := by
      have hh : 0≤(2+a)*(4*C+2176+d*(15+a)) := by positivity
      unfold K
      linarith
    calc
      _ ≤ (d+17)*(1+a)*(x*(L x)^2/P) := by
        have h := mul_le_mul_of_nonneg_left h₀ (show 0≤(d+17)*(1+a) by positivity)
        exact (by convert h using 1 <;> ring)
      _ ≤ K*(x/(L x)^c) := mul_le_mul h₁ hInv (by positivity) hK.le
      _ = _ := by ring
  · let Y := X/P
    have hylog : (L x)/4≤Real.log Y :=
      parent_child_log_lower hx hL2 hLogs' (le_of_lt (lt_of_not_ge hSmall))
    have hylog1 : 1≤Real.log Y := by linarith
    have hY0 : 0<Y := div_pos ((div_pos hx hP0).trans_le (le_of_lt (lt_of_not_ge hSmall))) hP0
    have hY : 1≤Y := by
      have h := (Real.log_le_log_iff zero_lt_one hY0).mp (by simpa using zero_le_one.trans hylog1)
      exact h
    have hX : 1≤X := hY.trans (div_le_self hX0 hP)
    have hYX : Y≤X := div_le_self hX0 hP
    have hYcut : Y≤x/P := div_le_div_of_nonneg_right hXx hP0.le
    have hU : 0<U := pos_of_mul_pos_left (show 0<U*V from zero_lt_one.trans_le hX) hV0
    have hV : 0<V := pos_of_mul_pos_right (show 0<U*V from zero_lt_one.trans_le hX) hU0
    have hDom := parent_conductor_mode_bounds b p hLarge hylog
    have hmod : (Nat.card (GI⧸Q):ℝ)≤(Real.log Y)^(D:ℝ) := by
      have h' : (Nat.card (GI⧸Q):ℝ)≤(L x)^b := by simpa [normI,L,x] using hNormBound
      exact h'.trans hDom.1
    obtain ⟨t,ht0,ht1,ht⟩ := bounded_shift_exists ψ
    let M := boxStepCount P
    let N := boxModeCount P
    let S := (taperRate (1/P) t/4)*(1/P^3)+8/((N:ℝ)*(1/P^3)^2)
    let u := Real.exp (-k*Real.sqrt (Real.log Y))
    let v := Real.exp (-(k/2)*Real.sqrt (L x))
    have hS : 0≤S := by unfold S taperRate; have hN : 0<N := boxModeCount_pos hP; positivity [Real.pi_pos]
    have hS' : S≤12/P^2 := box_taper_control hP ht0 ht1.le
    have huv : u≤v := by
      have h := Real.sqrt_le_sqrt hylog
      have he : Real.sqrt ((L x)/4)=Real.sqrt (L x)/2 := by rw [Real.sqrt_div hL0.le]; norm_num
      rw [he] at h
      exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hk.le)])
    have hF := hbox hW hH z hU hV Y hY hylog1 hYX Q hQ hmod ψ hψ t ht0 ht1 ht M N
      (boxStepCount_pos hP) (boxModeCount_pos hP) hDom.2 (1/P) (1/P^3) (1/P)
      (by positivity) (by positivity) (box_steps_control hP hX0)
    have hEnvelope := box_budget_envelope hx.le hX hXx hY hYX hL1 hP ha hd hC.le
      (Nat.cast_nonneg M) (ceil_power_bounds hP 2).2 (Nat.cast_nonneg N) (ceil_power_bounds hP 8).2
      hS hS' (Real.exp_pos _).le huv hlog hYcut
    have hb := hF.trans (by simpa only [u,d,a,S,div_eq_mul_inv] using hEnvelope)
    have hEt : P^10*x*(L x)^2*v≤x/(L x)^c := by
      calc
        _ = x*((L x)^(10*p+2)*v) := by unfold P; rw [←pow_mul, Nat.mul_comm p 10,pow_add]; ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hExp' hx.le).trans_eq (by ring)
    have hSt : P^2*Real.sqrt x*(L x)^2≤x/(L x)^c := by
      have he : P^2*Real.sqrt x*(L x)^2=(L x)^(2*p+2)*Real.sqrt x := by
        unfold P
        rw [←pow_mul,Nat.mul_comm p 2,pow_add]
        ring
      rw [he]
      exact hSq'
    refine hb.trans ?_
    have hBudget := add_le_add (mul_le_mul_of_nonneg_left hInv (show 0≤(d+17)*(1+a) by positivity))
      (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left hEt (show 0≤4*C by positivity))
        (mul_le_mul_of_nonneg_left hSt (by norm_num : (0:ℝ)≤2176)))
        (mul_le_mul_of_nonneg_left hInv (show 0≤d*(15+a) by positivity))) (show 0≤2+a by positivity))
    exact hBudget.trans_eq (by unfold K L x; ring)

end GoldbachDot.HinzPerronBoxCoordinates

end

section
namespace GoldbachDot.HinzPrimitivePrimeConditional
open HinzHighConductor HinzVaughan HinzDivisorMoment HinzHighPrimeMean HinzScalarPrimeInputs GoldenTypeI
open GoldenModulus (GMod)
open scoped Classical BigOperators

 


theorem all_primitive_prime_mean (sw : NonprincipalPrimeSW) (A : ℕ) :
    ∃ C X₀ : ℝ, 0<C ∧ 1≤X₀ ∧
    ∀ {r s W H Q : ℝ} (tr : r+s=1) (nm : r*s= -1), 1<r →
    ∀ (hw : 0<W) (hh : 0<H), X₀≤W*H → 2≤1+Real.log (W*H) → 1≤Q →
      Q≤Real.sqrt (W*H)/(1+Real.log (W*H))^(5*A+37) →
    ∀ (D : Finset GI), (∀ d∈D,d≠0 ∧ 1<normI (prin d) ∧ normI (prin d)≤Q) →
      (D:Set GI).InjOn prin → ∀ (J : ∀ d : GI,Finset (MulChar (GMod d) ℂ)),
      (∀ d∈D,∀ χ∈J d,GoldenGauss.PrimitiveOnCongruenceKernels χ) →
      (∑ d∈D,(∑ χ∈J d,pmax tr nm hw hh χ)/(Nat.card (GMod d)ˣ:ℝ)) ≤
      C*(W*H)/(1+Real.log (W*H))^A := by
  let T:=A+8
  obtain ⟨K,X₀,hK,hX₀,hsw⟩:=sw T (A+T)
  let HC:=highConstant A+16*c₀
  refine ⟨4*K+|HC|,X₀,by positivity,hX₀,?_⟩
  intro r s W H Q tr nm hr hw hh hx hL hQ hQ' D hd hi J hJ
  let x:=W*H
  let L:=1+Real.log x
  let small (d : GI):=normI (prin d)<2*L^(A+7)
  let S:=D.filter small
  let B:=D.filter (fun d=>¬small d)
  let f (d : GI):=(∑ χ∈J d,pmax tr nm hw hh χ)/(Nat.card (GMod d)ˣ:ℝ)
  have hl : 1≤L := by linarith
  have hp := zero_lt_one.trans_le hl
  have hx1 : 1≤x := hX₀.trans hx
  have hpow : 2*L^(A+7)≤L^T := by
    have h:=mul_le_mul_of_nonneg_right hL (pow_nonneg hp.le (A+7))
    change _≤L^(A+7+1)
    rw [pow_succ L (A+7),mul_comm (L^(A+7)) L]; exact h
  have P {d} (hm : d∈S) : d∈D ∧ normI (prin d)≤L^T :=
    ⟨(Finset.mem_filter.mp hm).1,le_trans (le_of_lt (Finset.mem_filter.mp hm).2) hpow⟩
  have hmax (d) (hm : d∈S) (χ) (hχ : χ∈J d) : pmax tr nm hw hh χ≤K*x/L^(A+T) := by
    apply ciSup_le; intro z
    have hpr:=hJ d (P hm).1 χ hχ
    have hne : χ≠1 := by
      intro he
      have hd' : prin d=⊤:= (HinzConductorCases.primitive_principal_iff_top hpr).mp he
      have htop : normI (prin d)=1 := by simp [hd',normI]
      have ht:=(hd d (P hm).1).2.1; linarith
    exact hsw tr nm hr hw hh hx (prin d) χ (prin_ne (hd d (P hm).1).1) (hd d (P hm).1).2.1 (P hm).2 hne hpr z
  have hsingle (d) (hm : d∈S) : f d ≤ K*x/L^(A+T) :=
    mean_bounded (hd d (P hm).1).1 _ _ (by have hx':=zero_lt_one.trans_le hx1; positivity) (hmax d hm)
  have hsCard:=(count_moduli tr nm hr (pow_pos hp T) S (fun d hm=>⟨(hd d (P hm).1).1,(P hm).2⟩)
    (hi.mono (Finset.filter_subset _ _)))
  have hsCard' : (S.card:ℝ) ≤ 4*L^T := hsCard.trans (by linarith [one_le_pow₀ (n:=T) hl])
  have hsMean : ∑ d∈S,f d ≤ 4*K*x/L^A := by
    calc
      _ ≤ ∑ _d∈S,K*x/L^(A+T) := Finset.sum_le_sum hsingle
      _ = (S.card:ℝ)*(K*x/L^(A+T)) := by simp
      _ ≤ 4*L^T*(K*x/L^(A+T)) := mul_le_mul_of_nonneg_right hsCard' (by have hx':=zero_lt_one.trans_le hx1; positivity)
      _ = _ := by rw [pow_add]; field_simp [hp.ne']; ring
  have hbMean : ∑ d∈B,f d ≤ HC*x/L^A := by
    apply high_prime_mean tr nm hr hw hh hx1 hL hQ A hQ' B
    · intro d hm; obtain ⟨hd',hlow⟩:=Finset.mem_filter.mp hm
      exact ⟨(hd d hd').1,le_of_not_gt hlow,(hd d hd').2.2⟩
    · exact hi.mono (Finset.filter_subset _ _)
    · exact fun d hm=>hJ d (Finset.mem_filter.mp hm).1
  change ∑ d∈D,f d ≤ _
  rw [←Finset.sum_filter_add_sum_filter_not D small]
  calc
    _ ≤ 4*K*x/L^A + HC*x/L^A := add_le_add hsMean hbMean
    _ ≤ 4*K*x/L^A + |HC| *x/L^A := add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self _) (zero_le_one.trans hx1)) (pow_nonneg hp.le _))
    _ = _ := by dsimp [x,L]; ring
end GoldbachDot.HinzPrimitivePrimeConditional

end
