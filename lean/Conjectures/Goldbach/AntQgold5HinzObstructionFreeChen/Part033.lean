import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part032
import Mathlib.Analysis.Fourier.AddCircle
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part029
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part024
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part005

section
namespace GoldbachDot.HinzAngularPrimeSum
open Complex Set Filter
open HinzMitsuiModes HinzGoldenSlope HinzPrincipalMangoldt HinzAngularMangoldt
open HinzPrimePsiBridge HinzVaughan HinzDivisorMoment HinzDivisorEnergy HinzSwitch
open scoped Classical BigOperators

noncomputable def idealTwist {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (k : ℤ) (q : Id) : ℂ := (lambdaI q:ℂ)*idealMode ht hn hr k q

theorem mode_pow {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (k : ℤ) (q : Id) (m : ℕ) :
    idealMode ht hn hr k (q^m) = (idealMode ht hn hr k q)^m := by
  induction m with
  | zero => simp [idealMode_one ht hn hr k]
  | succ m ih => rw [pow_succ,idealMode_mul ht hn hr k,ih,pow_succ]

variable {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) (k : ℤ)
theorem twistedCoeff_normFiber (n : ℕ) :
    twistedCoeff (W ht hn hr k) n = ∑ q∈bounded (n:ℝ) with idealNatNorm q=n, idealTwist ht hn hr k q := by
  let I := (bounded (n:ℝ)).filter (fun q=>idealNatNorm q=n)
  let J := normPrimePowerIdeals n
  let e : {j : PP // ppNorm j=n} ≃ {q : Id // q∈J} := primePowerFiberEquiv n
  have hJ (j : {j : PP // ppNorm j=n}) : idealTwist ht hn hr k (e j).val = twistWeight (W ht hn hr k) j.val := by
    change idealTwist ht hn hr k (goldenPrimePower j.val) = _
    rw [idealTwist,goldenPrimePower_weight,twistWeight,goldenPrimePower,mode_pow]
    rfl
  have hF : (∑' j : {j : PP // ppNorm j=n}, twistWeight (W ht hn hr k) j.val) = ∑ q∈J,idealTwist ht hn hr k q := by
    calc
      _ = ∑' j : {j : PP // ppNorm j=n},idealTwist ht hn hr k (e j).val := tsum_congr (fun j=>(hJ j).symm)
      _ = ∑' q : {q : Id // q∈J},idealTwist ht hn hr k q.val := e.tsum_eq (fun q : {q : Id // q∈J} => idealTwist ht hn hr k q.val)
      _ = _ := by rw [tsum_fintype]; exact Finset.sum_attach J (idealTwist ht hn hr k)
  have hS : J⊆I := by
    intro q hq
    obtain ⟨hB,hN,_⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hB,hN⟩
  change (∑' j : {j : PP // ppNorm j=n}, twistWeight (W ht hn hr k) j.val) = ∑ q∈I,idealTwist ht hn hr k q
  rw [hF]
  refine Finset.sum_subset hS (fun q hq hnot => ?_)
  have hq' := Finset.mem_filter.mp hq
  have hN : ¬∃ p:Id, Prime p ∧ ∃ j:ℕ, q=p^(j+1) := fun h => hnot
    (Finset.mem_filter.mpr ⟨hq'.1,hq'.2,h⟩)
  simp [idealTwist,lambdaI,hN]

 

theorem twistedCoeff_prefix_eq {x : ℝ} (hx : 0≤x) :
    (∑ n∈Finset.Icc 0 ⌊x⌋₊,twistedCoeff (W ht hn hr k) n) = ∑ q ∈ bounded x,idealTwist ht hn hr k q := by
  let I := bounded x
  let T := Finset.Icc 0 ⌊x⌋₊
  have hmap (q : Id) (hq : q∈I) : idealNatNorm q∈T := by
    apply Finset.mem_Icc.mpr
    refine ⟨Nat.zero_le _,(Nat.le_floor_iff hx).mpr ?_⟩
    exact (mem_bounded hx).mp hq |>.2
  have hf (n : ℕ) (hn : n∈T) :
      (bounded (n:ℝ)).filter (fun q=>idealNatNorm q=n) = I.filter (fun q=>idealNatNorm q=n) := by
    ext q
    rw [Finset.mem_filter,Finset.mem_filter,mem_bounded (Nat.cast_nonneg n),mem_bounded hx]
    constructor
    · rintro ⟨⟨h₀,hN⟩,he⟩
      exact ⟨⟨h₀,hN.trans ((Nat.le_floor_iff hx).mp (Finset.mem_Icc.mp hn).2)⟩,he⟩
    · rintro ⟨⟨h₀,hN⟩,he⟩
      refine ⟨⟨h₀,?_⟩,he⟩
      change (idealNatNorm q:ℝ)≤n
      rw [he]
  change (∑ n∈T,twistedCoeff (W ht hn hr k) n) = ∑ q∈I,idealTwist ht hn hr k q
  calc
    _ = ∑ n∈T,∑ q∈I with idealNatNorm q=n,idealTwist ht hn hr k q := by
      refine Finset.sum_congr rfl (fun n hn=>?_); rw [twistedCoeff_normFiber,hf n hn]
    _ = _ := Finset.sum_fiberwise_of_maps_to hmap _


noncomputable def thetaTwist (x : ℝ) : ℂ :=
  ∑ q ∈ bounded x with Prime q, (Real.log (normI q):ℂ)*idealMode ht hn hr k q

theorem twist_prime_power_error {x : ℝ} (hx : 1≤x) :
    ‖(∑ q ∈ bounded x,idealTwist ht hn hr k q)-thetaTwist ht hn hr k x‖≤
      (3*Real.sqrt x+1)*Real.log x := by
  have hx0 := zero_le_one.trans hx
  have hprime : (∑ q ∈ bounded x with Prime q,idealTwist ht hn hr k q)=thetaTwist ht hn hr k x := by
    apply Finset.sum_congr rfl
    intro q hq
    have hp := (Finset.mem_filter.mp hq).2
    have h := lambdaI_power q hp 0
    unfold idealTwist
    simp only [Nat.zero_add,pow_one] at h
    rw [h]
  rw [←Finset.sum_filter_add_sum_filter_not (bounded x) (fun q => Prime q) (idealTwist ht hn hr k),
    hprime,add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  have he : (∑ q ∈ bounded x with ¬Prime q,‖idealTwist ht hn hr k q‖) =
      ∑ q ∈ bounded x with ¬Prime q,lambdaI q := by
    apply Finset.sum_congr rfl
    intro q hq
    have hne := ((mem_bounded hx0).mp (Finset.mem_filter.mp hq).1).1
    have hLambda : 0≤lambdaI q := by
      unfold lambdaI
      split_ifs with h
      · exact Real.log_nonneg (normI_ge_one h.choose_spec.1.ne_zero)
      · exact le_rfl
    rw [idealTwist,norm_mul,Complex.norm_of_nonneg hLambda,idealMode_norm ht hn hr k q hne,mul_one]
  rw [he,←primeIdealPsi_sub_theta]
  exact (primeIdealPsi_theta_error ht hn hr hx).2

end GoldbachDot.HinzAngularPrimeSum

end

section
namespace GoldbachDot.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open HinzMitsuiAngle HinzMitsuiModes HinzAngularPrimeSum HinzAngularIdealPNT
open HinzTwistedTauberian HinzAngularMangoldt HinzPrimePsiBridge
open scoped Classical BigOperators Topology
open Filter MeasureTheory AddCircle
private local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1000000 in
abbrev SwitchCircle := AddCircle (1:ℝ)

set_option maxHeartbeats 1000000 in
noncomputable def idealAnglePoint {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) (q : Id) :
    SwitchCircle :=
  if hq : q≠⊥ then (rawAngle r s (canonicalGenerator ht hn hr q hq) : SwitchCircle) else 0

set_option maxHeartbeats 1000000 in
noncomputable def angularLambdaAvg {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (f : C(SwitchCircle,ℂ)) (x : ℝ) : ℂ :=
  (∑ q∈bounded x, (lambdaI q : ℂ)*f (idealAnglePoint ht hn hr q))/(x:ℂ)

set_option maxHeartbeats 1000000 in
noncomputable def angularHaarAvg (f : C(SwitchCircle,ℂ)) : ℂ :=
  ∫ z, f z ∂(haarAddCircle (T:=1))

set_option maxHeartbeats 1000000 in
private theorem idealAnglePoint_mode {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (k : ℤ) {q : Id} (hq : q≠⊥) :
    fourier k (idealAnglePoint ht hn hr q) = idealMode ht hn hr k q := by
  rw [idealAnglePoint,dite_eq_left hq,idealMode,dite_eq_left hq,fourier_coe_apply,phase]
  simp only [Complex.ofReal_one,div_one]

set_option maxHeartbeats 1000000 in
private theorem angularHaarAvg_mode (k : ℤ) :
    angularHaarAvg (fourier k) = if k=0 then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T:=1) k) 0
  rw [fourierCoeff,neg_zero] at h
  simpa [angularHaarAvg,fourier_zero,Pi.single_apply,eq_comm] using h

set_option maxHeartbeats 1000000 in
private theorem angularLambdaAvg_mode {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (k : ℤ) :
    Tendsto (angularLambdaAvg ht hn hr (fourier k)) atTop (nhds (angularHaarAvg (fourier k))) := by
  rw [angularHaarAvg_mode]
  by_cases hk : k=0
  · subst k
    rw [ite_eq_left rfl]
    have hh := HinzPrincipalIdealPNT.principal_ideal_psi_PNT ht hn hr
    have hC := Complex.continuous_ofReal.continuousAt.tendsto.comp hh
    apply hC.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    simp only [Function.comp_apply,Complex.ofReal_div,Complex.ofReal_sum]
    rw [←Complex.ofReal_sum,mangoldtCoeff_prefix_eq_primeIdealPsi hx,primeIdealPsi,angularLambdaAvg]
    simp only [fourier_zero,mul_one,Complex.ofReal_sum]
  · rw [ite_eq_right hk]
    obtain ⟨hRe,hIm⟩ := angular_modes_zero ht hn hr hk
    have hRe' := Complex.continuous_ofReal.continuousAt.tendsto.comp hRe
    have hIm' := (Complex.continuous_ofReal.continuousAt.tendsto.comp hIm).mul_const Complex.I
    have hL := hRe'.add hIm'
    simp only [Complex.ofReal_zero,zero_mul,add_zero] at hL
    apply hL.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    simp only [Function.comp_apply,countDiv,←Complex.re_sum,←Complex.im_sum]
    rw [←Complex.div_ofReal_re,←Complex.div_ofReal_im,Complex.re_add_im,twistedCoeff_prefix_eq ht hn hr k hx]
    unfold angularLambdaAvg
    congr 1
    exact Finset.sum_congr rfl (fun q hq=>by
      rw [idealTwist,idealAnglePoint_mode ht hn hr k ((mem_bounded hx).mp hq).1])

set_option maxHeartbeats 1000000 in
private theorem lambda_nonnegative (q : Id) : 0≤lambdaI q := by
  unfold lambdaI
  split_ifs with h
  · exact Real.log_nonneg (normI_ge_one h.choose_spec.1.ne_zero)
  · exact le_rfl

set_option maxHeartbeats 1000000 in
private theorem angularLambdaAvg_sub_bound {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (f g : C(SwitchCircle,ℂ)) {x : ℝ} (hx : 0<x) :
    ‖angularLambdaAvg ht hn hr f x-angularLambdaAvg ht hn hr g x‖≤
      (primeIdealPsi x/x)*‖f-g‖ := by
  rw [angularLambdaAvg,angularLambdaAvg,←sub_div,←Finset.sum_sub_distrib,norm_div,Complex.norm_of_nonneg hx.le]
  apply (div_le_iff₀ hx).mpr
  calc
    _ ≤ ∑ q∈bounded x,‖(lambdaI q:ℂ)*f (idealAnglePoint ht hn hr q)-
      (lambdaI q:ℂ)*g (idealAnglePoint ht hn hr q)‖ := norm_sum_le _ _
    _ ≤ ∑ q∈bounded x,lambdaI q*‖f-g‖ := by
      refine Finset.sum_le_sum (fun q _=>?_ )
      rw [←mul_sub,norm_mul,Complex.norm_of_nonneg (lambda_nonnegative q)]
      exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm (f-g) _) (lambda_nonnegative q)
    _ = _ := by rw [←Finset.sum_mul,primeIdealPsi]; field_simp

set_option maxHeartbeats 1000000 in
private theorem angularHaarAvg_sub_bound (f g : C(SwitchCircle,ℂ)) :
    ‖angularHaarAvg f-angularHaarAvg g‖≤‖f-g‖ := by
  have hf : Integrable f (haarAddCircle (T:=1)) :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg : Integrable g (haarAddCircle (T:=1)) :=
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [angularHaarAvg,angularHaarAvg,←integral_sub hf hg]
  have h := norm_integral_le_of_norm_le_const (μ:=haarAddCircle (T:=1))
    (ae_of_all _ fun p => ContinuousMap.norm_coe_le_norm (f-g) p)
  simpa using h

set_option maxHeartbeats 1000000 in
private theorem angularLambdaAvg_span {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (f : C(SwitchCircle,ℂ)) (hf : f∈Submodule.span ℂ (Set.range (fourier (T:=1)))) :
    Tendsto (angularLambdaAvg ht hn hr f) atTop (nhds (angularHaarAvg f)) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k,rfl⟩ := hf
    exact angularLambdaAvg_mode ht hn hr k
  | zero =>
    have hz : angularLambdaAvg ht hn hr 0 = (fun _ : ℝ => (0:ℂ)) := by
      funext x; simp [angularLambdaAvg]
    rw [hz,angularHaarAvg]
    simpa only [ContinuousMap.zero_apply,integral_zero] using
      (show Tendsto (fun _ : ℝ => (0:ℂ)) atTop (nhds 0) from tendsto_const_nhds)
  | add f g hf hg hF hG =>
    have hF' : Integrable f (haarAddCircle (T:=1)) :=
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
    have hG' : Integrable g (haarAddCircle (T:=1)) :=
      g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
    have he : angularHaarAvg (f+g)=angularHaarAvg f+angularHaarAvg g :=
      integral_add (μ:=haarAddCircle (T:=1)) hF' hG'
    rw [he]
    apply (hF.add hG).congr
    intro x
    simp only [angularLambdaAvg,ContinuousMap.add_apply,mul_add,Finset.sum_add_distrib,add_div]
  | smul a f hf hF =>
    have he : angularHaarAvg (a • f)=a • angularHaarAvg f :=
      integral_smul (μ:=haarAddCircle (T:=1)) a f
    rw [he]
    apply (tendsto_const_nhds.smul hF).congr
    intro x
    simp only [angularLambdaAvg,ContinuousMap.smul_apply,smul_eq_mul]
    rw [←mul_div_assoc,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun _ _=>by ring)

set_option maxHeartbeats 1000000 in
theorem angularLambda_continuous_PNT {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (f : C(SwitchCircle,ℂ)) :
    Tendsto (angularLambdaAvg ht hn hr f) atTop (nhds (angularHaarAvg f)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let F : Submodule ℂ C(SwitchCircle,ℂ) := Submodule.span ℂ (Set.range (fourier (T:=1)))
  have hf : f∈closure (F : Set C(SwitchCircle,ℂ)) := by
    change f∈(F.topologicalClosure : Set C(SwitchCircle,ℂ))
    rw [show F.topologicalClosure=⊤ from span_fourier_closure_eq_top]
    trivial
  obtain ⟨g,hg,hfg⟩ := Metric.mem_closure_iff.mp hf (ε/8) (by positivity)
  obtain ⟨T,hT,hPsi⟩ := golden_primeIdealPsiPNT ht hn hr 1 zero_lt_one
  have hG := Metric.tendsto_nhds.mp (angularLambdaAvg_span ht hn hr g hg) (ε/2) (by positivity)
  filter_upwards [hG,eventually_ge_atTop T] with x hg' hx
  have hx0 := zero_lt_one.trans (hT.trans_le hx)
  have hbound : primeIdealPsi x/x≤2 := (div_le_iff₀ hx0).mpr (by
    have h := (le_abs_self _).trans (hPsi x hx)
    linarith)
  have h₁ := (angularLambdaAvg_sub_bound ht hn hr f g hx0).trans
    (mul_le_mul_of_nonneg_right hbound (norm_nonneg _))
  have h₂ := angularHaarAvg_sub_bound f g
  rw [dist_eq_norm] at hfg hg' ⊢
  have h₃ := norm_sub_rev (angularHaarAvg f) (angularHaarAvg g)
  calc
    _ ≤ ‖angularLambdaAvg ht hn hr f x-angularLambdaAvg ht hn hr g x‖+
        ‖angularLambdaAvg ht hn hr g x-angularHaarAvg g‖+‖angularHaarAvg f-angularHaarAvg g‖ := by
      rw [h₃]
      exact (norm_sub_le_norm_sub_add_norm_sub
        (angularLambdaAvg ht hn hr f x) (angularHaarAvg g) (angularHaarAvg f)).trans
        (add_le_add_left (norm_sub_le_norm_sub_add_norm_sub _ (angularLambdaAvg ht hn hr g x) _) _)
    _ < _ := by linarith

end GoldbachDot.HinzSwitch

end

section
namespace GoldbachDot.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open HinzMitsuiAngle HinzMitsuiModes
open scoped Classical BigOperators Topology Interval
open Filter MeasureTheory AddCircle Set
private local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 900000 in
noncomputable def idealAngleVal {r s : ℝ} (ht : r+s=1) (hn : r*s= -1)
    (hr : 1<r) (q : Id) : ℝ :=
  if hq : q≠⊥ then rawAngle r s (canonicalGenerator ht hn hr q hq) else 0

set_option maxHeartbeats 900000 in
theorem idealAngleVal_mem {r s : ℝ} (ht : r+s=1) (hn : r*s= -1)
    (hr : 1<r) (q : Id) : idealAngleVal ht hn hr q∈Set.Ico 0 1 := by
  by_cases hq : q=⊥
  · simp [idealAngleVal,hq]
  · rw [idealAngleVal,dite_eq_left hq]
    exact (canonical_spec ht hn hr q hq).2.2

set_option maxHeartbeats 900000 in
theorem idealAnglePoint_eq {r s : ℝ} (ht : r+s=1) (hn : r*s= -1)
    (hr : 1<r) (q : Id) :
    idealAnglePoint ht hn hr q=(idealAngleVal ht hn hr q:SwitchCircle) := by
  by_cases hq : q=⊥ <;> simp [idealAnglePoint,idealAngleVal,hq]

set_option maxHeartbeats 900000 in
noncomputable def angularLambdaClosed {r s : ℝ} (ht : r+s=1) (hn : r*s= -1)
    (hr : 1<r) (l u x : ℝ) : ℝ :=
  ∑ q∈bounded x with idealAngleVal ht hn hr q∈Icc l u,lambdaI q

set_option maxHeartbeats 900000 in
private theorem lam_nonneg (q : Id) : 0≤lambdaI q := by
  unfold lambdaI
  split_ifs with h
  · exact Real.log_nonneg (normI_ge_one h.choose_spec.1.ne_zero)
  · exact le_rfl

set_option maxHeartbeats 900000 in
theorem angularLambda_closed_upper {r s l u ε : ℝ} (ht : r+s=1) (hn : r*s= -1)
    (hr : 1<r) (hlu : l≤u) (hwidth : u-l<1) (hε : 0<ε) :
    ∀ᶠ x : ℝ in atTop, angularLambdaClosed ht hn hr l u x≤(u-l+ε)*x := by
  let d := min (ε/4) ((1-(u-l))/4)
  have hd : 0<d := lt_min (by positivity) (by linarith)
  have hd1 : d≤ε/4 := min_le_left _ _
  have hd2 : d≤(1-(u-l))/4 := min_le_right _ _
  let a := l-d
  let b := u+d
  have hab : a≤b := by dsimp [a,b]; linarith
  have hB : b≤a+1 := by dsimp [a,b]; linarith
  let g (t : ℝ) := max 0 (min 1 (min ((t-a)/d) ((b-t)/d)))
  have hg : Continuous g := by dsimp only [g]; fun_prop
  have hg0 (t : ℝ) : 0≤g t := le_max_left _ _
  have hg1 (t : ℝ) : g t≤1 := max_le (by norm_num) (min_le_left _ _)
  have hgR (t : ℝ) (htb : b≤t) : g t=0 := by
    apply max_eq_left
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le))
  have hgA : g a=0 := by simp [g]
  have hgI (t : ℝ) (h : t∈Icc l u) : g t=1 := by
    have h₁ : 1≤(t-a)/d := (le_div_iff₀ hd).mpr (by dsimp [a]; linarith [h.1])
    have h₂ : 1≤(b-t)/d := (le_div_iff₀ hd).mpr (by dsimp [b]; linarith [h.2])
    simp only [g,min_eq_left (le_min h₁ h₂),max_eq_right (show (0:ℝ)≤1 by norm_num)]
  let v (t : ℝ) : ℂ := g t
  have hv : Continuous v := Complex.continuous_ofReal.comp hg
  let f : C(SwitchCircle,ℂ) :=
    ⟨liftIoc (1:ℝ) a v,liftIoc_continuous
      (show v a=v (a+1) by dsimp [v]; rw [hgA,hgR _ hB]) hv.continuousOn⟩
  have ha₀ : (angularHaarAvg f).re ≤ u-l+ε/2 := by
    have hV : angularHaarAvg f = (∫ t in a..a+1,g t : ℝ) := by
      rw [angularHaarAvg,integral_haarAddCircle,inv_one,one_smul]
      change (∫ z : SwitchCircle,liftIoc 1 a v z) = _
      rw [integral_liftIoc_eq_intervalIntegral]
      exact intervalIntegral.integral_ofReal
    rw [hV,Complex.ofReal_re]
    have hzero : (∫ t in b..a+1,g t)=0 := by
      rw [←intervalIntegral.integral_zero]
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hB] at ht
      exact hgR t ht.1
    rw [←intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable a b)
      (hg.intervalIntegrable b (a+1)),hzero,add_zero]
    calc
      _ ≤ ∫ _t in a..b,(1:ℝ) := intervalIntegral.integral_mono_on hab (hg.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) (fun t _=>hg1 t)
      _ ≤ _ := by simp; dsimp [a,b]; linarith
  have hConv := Metric.tendsto_nhds.mp (angularLambda_continuous_PNT ht hn hr f) (ε/2) (by positivity)
  filter_upwards [hConv,eventually_ge_atTop (1:ℝ)] with x hx hx1
  have hx0 := zero_lt_one.trans_le hx1
  rw [dist_eq_norm] at hx
  have hApproach : (angularLambdaAvg ht hn hr f x).re ≤ (angularHaarAvg f).re+ε/2 := by
    have h := Complex.re_le_norm (angularLambdaAvg ht hn hr f x-angularHaarAvg f)
    rw [Complex.sub_re] at h
    linarith
  have hNon (p : SwitchCircle) : 0≤(f p).re := by
    change 0≤(liftIoc 1 a v p).re
    simpa only [liftIoc,Function.comp_apply,Set.domRestrict_apply,v,Complex.ofReal_re] using
      hg0 ((equivIoc (1:ℝ) a p):ℝ)
  have hOne (q : Id) (hq : idealAngleVal ht hn hr q∈Icc l u) :
      (f (idealAnglePoint ht hn hr q)).re=1 := by
    have hh : idealAngleVal ht hn hr q∈Ioc a (a+1) := by
      refine ⟨?_ ,?_⟩
      · dsimp [a]; linarith [hq.1]
      · dsimp [a]; linarith [hq.2]
    rw [idealAnglePoint_eq]
    change (liftIoc 1 a v (idealAngleVal ht hn hr q:SwitchCircle)).re=1
    rw [liftIoc_coe_apply hh]
    exact hgI _ hq
  have hS : angularLambdaClosed ht hn hr l u x/x≤(angularLambdaAvg ht hn hr f x).re := by
    rw [angularLambdaAvg,Complex.div_ofReal_re,Complex.re_sum]
    apply div_le_div_of_nonneg_right _ hx0.le
    unfold angularLambdaClosed
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum (fun q hq => ?_)
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    by_cases hθ : idealAngleVal ht hn hr q∈Icc l u
    · rw [ite_eq_left hθ,hOne q hθ,mul_one]
    · rw [ite_eq_right hθ]; exact mul_nonneg (lam_nonneg q) (hNon _)
  exact (div_le_iff₀ hx0).mp (hS.trans (by linarith))
end GoldbachDot.HinzSwitch

end

section
namespace GoldbachDot.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open HinzMobius GoldenDirectSieve UniqueFactorizationMonoid Filter
open scoped Classical BigOperators
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

set_option maxHeartbeats 900000 in
private theorem sift_zero (ξ : GZ) (β : GZ) : siftCondition ξ 0 β := by
  intro p hp _
  obtain ⟨hP,hN⟩ := (mem_lemma2SmallPrimes (le_refl (0:ℝ))).mp (Finset.mem_filter.mp hp).1
  linarith [normI_ge_one hP.ne_zero]

set_option maxHeartbeats 900000 in
theorem switchedSet_zero_eq {r s : ℝ} (ht : r+s=1) (hn : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) :
    switchedSet ht hn ξ hr hs 0=strictBox ht hn hr hs := by
  unfold switchedSet
  exact Finset.filter_true_of_mem (fun β _=>sift_zero ξ β)

set_option maxHeartbeats 900000 in
theorem switchedQuotientBox_zero_eq {r s : ℝ} (ht : r+s=1) (hn : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (a : GZ) :
    switchedQuotientBox ht hn ξ hr hs 0 a=quotientBox ht hn hr hs a := by
  unfold switchedQuotientBox
  exact Finset.filter_true_of_mem (fun η _=>sift_zero ξ (a*η))

set_option maxHeartbeats 900000 in
noncomputable def paperSwitchM {r s : ℝ} (ht : r+s=1) (hn : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) : ℝ :=
  ∑ β∈strictBox ht hn hr hs,paperA₀ ξ (σ r ξ*σ s ξ) β

set_option maxHeartbeats 900000 in
theorem paperSwitchM_nonneg {r s : ℝ} (ht : r+s=1) (hn : r*s= -1)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (hx : 1<σ r ξ*σ s ξ) :
    0≤paperSwitchM ht hn ξ hr hs :=
  Finset.sum_nonneg (fun β _ => Finset.sum_nonneg (fun _m hm => rowWeight_nonneg hx hm β))

set_option maxHeartbeats 900000 in
theorem paperSwitchM_quotient_rows {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr1 : 1<r)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (hx : 1<σ r ξ*σ s ξ) :
    let x := σ r ξ*σ s ξ
    ∃ a : Pair→GZ,
      (∀ m∈paperPairs ξ x, prin (a m)=pairIdeal m ∧ 0<σ r (a m) ∧ 0<σ s (a m) ∧
        σ r ξ/σ r (a m)*(σ s ξ/σ s (a m))=x/normI (pairIdeal m) ∧
        σ r ξ/σ r (a m)+σ s ξ/σ s (a m)≤4*Real.sqrt (x/normI (pairIdeal m))) ∧
      paperSwitchM ht hn ξ hr hs =
        ∑ m∈paperPairs ξ x, ∑ η∈quotientBox ht hn hr hs (a m),
          lambdaI (prin η)/Real.log (x/normI (pairIdeal m)) := by
  obtain ⟨a,ha,h⟩ := switched_sum_reindex_quotient_balanced ht hn hr1 ξ hr hs 0 hx
  refine ⟨a,ha,?_⟩
  simpa only [paperSwitchM,switchedSet_zero_eq,switchedQuotientBox_zero_eq] using h

set_option maxHeartbeats 900000 in
theorem paperPair_quotient_area_lower {ξ : GZ} {x : ℝ} (hx : 1<x) {m : Pair}
    (hm : m∈paperPairs ξ x) : x^(1/3:ℝ)<x/normI (pairIdeal m) := by
  have hN := zero_lt_one.trans_le (normI_ge_one (pair_norm_lt hx hm).1)
  have hx0 := zero_lt_one.trans hx
  have h₁ := zero_lt_one.trans_le (normI_ge_one ((mem_paperPairs hx).mp hm).1.ne_zero)
  have h₂ := zero_lt_one.trans_le (normI_ge_one ((mem_paperPairs hx).mp hm).2.1.ne_zero)
  have hg := paperPairs_log_gap hx hm
  have he : Real.log (x/normI (pairIdeal m)) =
      (1-pairLogCoordinate x m.1-pairLogCoordinate x m.2)*Real.log x := by
    rw [Real.log_div hx0.ne' hN.ne',normI_mul,Real.log_mul h₁.ne' h₂.ne']
    unfold pairLogCoordinate
    field_simp [(Real.log_pos hx).ne']
    ring
  apply lt_of_not_ge
  intro h
  have hh := Real.log_le_log (div_pos hx0 hN) h
  rw [Real.log_rpow hx0,he] at hh
  have ht := mul_lt_mul_of_pos_right hg (Real.log_pos hx)
  linarith

set_option maxHeartbeats 900000 in
noncomputable def lambdaStrictBox {r s W H : ℝ} (ht : r+s=1) (hn : r*s= -1)
    (hW : 0<W) (hH : 0<H) : ℝ :=
  ∑ η∈strictBox ht hn hW hH,lambdaI (prin η)

 


set_option maxHeartbeats 900000 in
theorem paperSwitchM_le_pair_sum {r s C Y : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr1 : 1<r)
    (ξ : GZ) (hr : 0<σ r ξ) (hs : 0<σ s ξ) (hx : 1<σ r ξ*σ s ξ)
    (hY : Y≤(σ r ξ*σ s ξ)^(1/3:ℝ))
    (hb : ∀ {W H : ℝ} (hW : 0<W) (hH : 0<H), Y≤W*H →
      W+H≤4*Real.sqrt (W*H) → lambdaStrictBox ht hn hW hH≤C*(W*H)) :
    let x := σ r ξ*σ s ξ
    paperSwitchM ht hn ξ hr hs ≤ C*x*paperPairNormSum ξ x := by
  let x := σ r ξ*σ s ξ
  obtain ⟨a,ha,hM⟩ := paperSwitchM_quotient_rows ht hn hr1 ξ hr hs hx
  change _≤C*x*paperPairNormSum ξ x
  rw [hM,paperPairNormSum,Finset.mul_sum]
  refine Finset.sum_le_sum (fun m hm=>?_ )
  obtain ⟨hI,hAr,hAs,hArea,hBal⟩ := ha m hm
  have hX := hY.trans (paperPair_quotient_area_lower hx hm).le
  have hL := pair_log_pos hx hm
  have hN : normI (pairIdeal m)=normI m.1*normI m.2 := normI_mul _ _
  have hh := hb (div_pos hr hAr) (div_pos hs hAs) (hArea ▸ hX) (hArea ▸ hBal)
  rw [hArea] at hh
  rw [quotientBox,dite_eq_left hAr,dite_eq_left hAs,←Finset.sum_div]
  change lambdaStrictBox ht hn (div_pos hr hAr) (div_pos hs hAs)/Real.log (x/normI (pairIdeal m))≤_
  refine (div_le_div_of_nonneg_right hh hL.le).trans_eq ?_
  rw [←hN]
  ring

end GoldbachDot.HinzSwitch

end

section
namespace GoldbachDot.HinzSwitch
open GoldenTypeI HinzVaughan HinzDivisorEnergy HinzDivisorMoment
open HinzMitsuiAngle HinzMitsuiModes HinzMitsuiPolar
open scoped Classical BigOperators Topology
open Set
private noncomputable instance : IsDomain GZ := QuadraticAlgebra.Int.isDomain_iff.mpr HinzBridge.discr_not_square
private noncomputable instance : IsPrincipalIdealRing GZ := HinzBridge.golden_principal_ideals
private noncomputable instance : Infinite GZ := Module.Free.infinite ℤ GZ

set_option maxHeartbeats 900000 in
theorem angle_floor_decomposition {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {β : GZ} (hβ : 0<σ r β ∧ 0<σ s β) :
    β = canonicalGenerator ht hn hr (prin β)
      (prin_ne (by rintro rfl; simp [σ] at hβ)) *
        (↑(periodUnit^⌊rawAngle r s β⌋) : GI) ∧
      rawAngle r s β=idealAngleVal ht hn hr (prin β)+(⌊rawAngle r s β⌋:ℤ) := by
  have hβ0 : β≠0 := by rintro rfl; simp [σ] at hβ
  let I := prin β
  let a := canonicalGenerator ht hn hr I (prin_ne hβ0)
  have ha := canonical_spec ht hn hr I (prin_ne hβ0)
  obtain ⟨k,hk,hraw⟩ := positive_generators_related ht hn hr ha.2.1 hβ ha.1
  have hθ : idealAngleVal ht hn hr I=rawAngle r s a := by
    exact dite_eq_left (prin_ne hβ0)
  have hfloor : ⌊rawAngle r s β⌋=k := by
    rw [Int.floor_eq_iff,hraw]
    constructor <;> linarith [ha.2.2.1,ha.2.2.2]
  rw [hfloor]
  exact ⟨hk,hraw.trans (by rw [hθ])⟩

set_option maxHeartbeats 900000 in
theorem ideal_angle_floor_injective {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {β γ : GZ} (hβ : 0<σ r β ∧ 0<σ s β) (hγ : 0<σ r γ ∧ 0<σ s γ)
    (hI : prin β=prin γ) (hj : ⌊rawAngle r s β⌋=⌊rawAngle r s γ⌋) :
    β=γ := by
  obtain ⟨k,hk,hθ⟩ := positive_generators_related ht hn hr hβ hγ hI
  rw [hθ,Int.floor_add_intCast] at hj
  have hk0 : k=0 := by omega
  simpa [hk0] using hk.symm

set_option maxHeartbeats 900000 in
noncomputable def angleCellElements {r s W H : ℝ} (ht : r+s=1) (hn : r*s= -1)
    (hW : 0<W) (hH : 0<H) (j : ℤ) (l u : ℝ) : Finset GZ :=
  (strictBox ht hn hW hH).filter (fun β => rawAngle r s β∈Ico ((j:ℝ)+l) ((j:ℝ)+u))

set_option maxHeartbeats 900000 in
theorem angleCellElements_norm_cap {r s W H l u : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (hW : 0<W) (hH : 0<H) (j : ℤ) (hl : 0≤l) (hu : u≤1) :
    let P := Real.log (r^2)
    let c := Real.log (W/H)/(2*P)
    let Y := W*H*Real.exp (2*P*(u-l))*Real.exp (-(2*P)*|(j:ℝ)+l-c|)
    ∑ β∈angleCellElements ht hn hW hH j l u,lambdaI (prin β)≤
      angularLambdaClosed ht hn hr l u Y := by
  let P := Real.log (r^2)
  let c := Real.log (W/H)/(2*P)
  let Y := W*H*Real.exp (2*P*(u-l))*Real.exp (-(2*P)*|(j:ℝ)+l-c|)
  let B := angleCellElements ht hn hW hH j l u
  have hP : 0<P := Real.log_pos (by nlinarith)
  have hY : 0<Y := by dsimp [Y]; positivity
  have hdata (β : GZ) (hβ : β∈B) :
      (0<σ r β ∧ 0<σ s β) ∧ ⌊rawAngle r s β⌋=j ∧
        idealAngleVal ht hn hr (prin β)∈Icc l u ∧ normI (prin β)≤Y := by
    obtain ⟨hbox,hθ⟩ := Finset.mem_filter.mp hβ
    obtain ⟨hx₀,hx,hy₀,hy⟩ := (mem_strictBox ht hn hW hH).mp hbox
    have hj : ⌊rawAngle r s β⌋=j := Int.floor_eq_iff.mpr ⟨
      (le_add_of_nonneg_right hl).trans hθ.1,
      hθ.2.trans_le (add_le_add_right hu _)⟩
    have hθ' := (angle_floor_decomposition ht hn hr ⟨hx₀,hy₀⟩).2
    rw [hj] at hθ'
    refine ⟨⟨hx₀,hy₀⟩,hj,⟨?_,?_⟩,?_⟩
    · linarith [hθ.1]
    · linarith [hθ.2]
    have h1 := (rectangle_iff_norm_cap hr hW hH ⟨hx₀,hy₀⟩).mp ⟨hx.le,hy.le⟩
    rw [boxCap_tent hP hW hH] at h1
    have hlip : |(j:ℝ)+l-c| ≤ |rawAngle r s β-c|+(u-l) := by
      have hh := abs_sub_abs_le_abs_sub ((j:ℝ)+l-c) (rawAngle r s β-c)
      rw [show (j:ℝ)+l-c-(rawAngle r s β-c)=(j:ℝ)+l-rawAngle r s β by ring,
        abs_of_nonpos (sub_nonpos.mpr hθ.1)] at hh
      linarith [hθ.2]
    have hExp : Real.exp (-(2*P)*|rawAngle r s β-c|)≤
          Real.exp (2*P*(u-l))*Real.exp (-(2*P)*|(j:ℝ)+l-c|) := by
      rw [←Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_left hlip (by positivity : 0≤2*P)]
    rw [norm_prin ht hn hx₀.le hy₀.le]
    exact h1.trans (by
      rw [show Y=W*H*(Real.exp (2*P*(u-l))*Real.exp (-(2*P)*|(j:ℝ)+l-c|)) by dsimp [Y]; ring]
      exact mul_le_mul_of_nonneg_left hExp (mul_nonneg hW.le hH.le))
  have hI : Set.InjOn prin B := fun β hβ γ hγ h =>
    ideal_angle_floor_injective ht hn hr (hdata β hβ).1 (hdata γ hγ).1 h
      ((hdata β hβ).2.1.trans (hdata γ hγ).2.1.symm)
  have hSub : B.image prin ⊆ (bounded Y).filter (fun q => idealAngleVal ht hn hr q∈Icc l u) := by
    intro q hq
    obtain ⟨β,hβ,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hβpos,_,hθ,hN⟩ := hdata β hβ
    have hβ0 : β≠0 := by rintro rfl; simp [σ] at hβpos
    exact Finset.mem_filter.mpr ⟨(mem_bounded hY.le).mpr ⟨prin_ne hβ0,hN⟩,hθ⟩
  change ∑ β∈B,lambdaI (prin β)≤_
  rw [←Finset.sum_image hI]
  exact Finset.sum_le_sum_of_subset_of_nonneg hSub (fun q _ _=>by
    unfold lambdaI
    split_ifs with h
    · exact Real.log_nonneg (normI_ge_one h.choose_spec.1.ne_zero)
    · exact le_rfl)

end GoldbachDot.HinzSwitch

end
