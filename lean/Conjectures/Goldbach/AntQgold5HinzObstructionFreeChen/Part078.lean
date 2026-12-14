import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part061
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part048
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part062
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part020

section
namespace GoldbachDot.HinzMitsuiPrincipalPerron
open Complex Set Filter MeasureTheory HinzRieszPerronKernel
open HinzPerronUnsmoothing HinzPrincipalMangoldt HinzPerronRightMass
open scoped Classical BigOperators

noncomputable def principalRieszError (a : ℕ→ℂ) (x : ℝ) : ℂ :=
  unscaled a x-(((x-1)^2/2:ℝ):ℂ)

theorem coeff_prefix_main_bound {a : ℕ→ℂ} {x h C : ℝ}
    (hx : 0≤x) (hh : 0<h) (hC : 0≤C)
    (ha : ∀ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊,‖a n‖≤C) :
    ‖dirichletPrefix a x-(x:ℂ)‖≤
      (‖principalRieszError a (x+h)‖+‖principalRieszError a x‖)/h+(h+1)*C+(h/2+1) := by
  let E := ∑ n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊,((x+h-(n:ℝ):ℝ):ℂ)*a n
  have hE : ‖E‖≤h*(h+1)*C := by
    have hrow (n : ℕ) (hn : n∈Finset.Ioc ⌊x⌋₊ ⌊x+h⌋₊) :
        ‖((x+h-(n:ℝ):ℝ):ℂ)*a n‖≤h*C := by
      have hn_hi := (Nat.le_floor_iff (show 0≤x+h by linarith)).mp (Finset.mem_Ioc.mp hn).2
      have hn_lo : x<n := by
        by_contra! hb
        exact (not_lt_of_ge ((Nat.le_floor_iff hx).mpr hb)) (Finset.mem_Ioc.mp hn).1
      rw [norm_mul,Complex.norm_of_nonneg (sub_nonneg.mpr hn_hi)]
      exact mul_le_mul (by linarith) (ha n hn) (norm_nonneg _) hh.le
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum hrow)).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Ioc]
    have hfloor : (⌊x+h⌋₊:ℝ)≤x+h := Nat.floor_le (by linarith)
    have hxfl := Nat.lt_floor_add_one x
    have hn : ⌊x⌋₊ ≤ ⌊x+h⌋₊ := Nat.floor_mono (by linarith)
    rw [Nat.cast_sub hn]
    exact (mul_le_mul_of_nonneg_right (show (⌊x+h⌋₊:ℝ)-⌊x⌋₊≤h+1 by linarith)
      (mul_nonneg hh.le hC)).trans_eq (by ring)
  have hi := unscaled_diff_exact (a:=a) hx hh
  change unscaled a (x+h)-unscaled a x=(h:ℂ)*dirichletPrefix a x+E at hi
  let R : ℂ := ((h*(h/2-1):ℝ):ℂ)
  have hR : ‖R‖≤h*(h/2+1) := by
    unfold R
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos hh]
    exact mul_le_mul_of_nonneg_left ((abs_sub (h/2) (1:ℝ)).trans_eq
      (by rw [abs_of_nonneg (by linarith : 0≤h/2),abs_one])) hh.le
  have he : (h:ℂ)*(dirichletPrefix a x-(x:ℂ)) =
      principalRieszError a (x+h)-principalRieszError a x-E+R := by
    unfold principalRieszError R
    push_cast
    linear_combination -hi
  have hnorm :
      h*‖dirichletPrefix a x-(x:ℂ)‖ ≤ ‖principalRieszError a (x+h)‖+‖principalRieszError a x‖+
        h*(h+1)*C+h*(h/2+1) := calc
    _ = ‖(h:ℂ)*(dirichletPrefix a x-(x:ℂ))‖ := by rw [norm_mul,Complex.norm_of_nonneg hh.le]
    _ = _ := by rw [he]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) hE)) hR)
  have hm : ‖dirichletPrefix a x-(x:ℂ)‖ ≤
      (‖principalRieszError a (x+h)‖+‖principalRieszError a x‖+h*(h+1)*C+h*(h/2+1))/h :=
    (le_div_iff₀ hh).mpr (by simpa only [mul_comm ‖dirichletPrefix a x-(x:ℂ)‖ h] using hnorm)
  refine hm.trans_eq ?_
  field_simp [hh.ne'] <;> ring

theorem prefix_main_rate {a : ℕ→ℂ} (ha : ∀ n,‖a n‖≤mangoldtCoeff n)
    {x k C : ℝ} (hx : 1≤x) (hL : 1≤Real.log x) (hk : 0≤k) (hk' : k≤1/8) (hC : 0≤C)
    (hs : ∀ y ∈ Set.Icc x (2*x), ‖principalRieszError a y‖≤
      C*(y^2*Real.log y*Real.exp (-k*Real.sqrt (Real.log y)))) :
    ‖dirichletPrefix a x-(x:ℂ)‖≤(9*C+10)*(x*Real.log x*Real.exp (-(k/4)*Real.sqrt (Real.log x))) := by
  let L := Real.log x
  let S := Real.sqrt L
  let U := Real.exp (-(k/4)*S)
  let h := x*U
  let y := x+h
  have hx0 : 0<x := by linarith
  have hL' : 1≤L := hL
  have hL0 : 0≤L := by linarith
  have hS1 : 1≤S := Real.one_le_sqrt.mpr hL
  have hS2 : S^2=L := Real.sq_sqrt hL0
  have hSL : S≤L := by nlinarith [mul_nonneg (show 0≤S-1 by linarith) (show 0≤S by linarith)]
  have hU : 0<U := Real.exp_pos _
  have hU1 : U≤1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hh : 0<h := mul_pos hx0 hU
  have hxY : x≤y := by unfold y; linarith
  have hY2 : y≤2*x := by
    have he := mul_le_mul_of_nonneg_left hU1 hx0.le
    unfold y h
    linarith
  have hy0 : 0<y := hx0.trans_le hxY
  have hLg : L≤Real.log y := Real.log_le_log hx0 hxY
  have hLg0 : 0≤Real.log y := hL0.trans hLg
  have hLg2 : Real.log y≤2*L := by
    have he := Real.log_le_log hy0 hY2
    rw [Real.log_mul (by norm_num) hx0.ne'] at he
    have h2 : Real.log 2≤1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  have hhi : 1≤h := by
    have he : h=Real.exp (L-(k/4)*S) := by
      rw [Real.exp_sub, Real.exp_log hx0]
      unfold h U
      rw [neg_mul,Real.exp_neg]; rfl
    rw [he,Real.one_le_exp_iff]
    exact sub_nonneg.mpr (by
      calc
        (k/4)*S≤1*S := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        _ ≤ L := by simpa using hSL)
  have hdec : Real.exp (-k*Real.sqrt (Real.log y))≤Real.exp (-k*S) := by
    apply Real.exp_le_exp.mpr
    have he := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hLg) hk
    change k*S≤_ at he
    linarith
  have hxB := hs x ⟨le_rfl,by linarith⟩
  have hyB := hs y ⟨hxY,hY2⟩
  have hyB' : ‖principalRieszError a y‖≤8*C*(x^2*L*Real.exp (-k*S)) := by
    have hySq : y^2≤(2*x)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hY2) (show 0≤2*x+y by positivity)]
    calc
      _ ≤ C*((2*x)^2*(2*L)*Real.exp (-k*S)) := hyB.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul hySq hLg2 hLg0 (sq_nonneg _)) hdec (by positivity) (by positivity)) hC)
      _ = _ := by ring
  have hres := coeff_prefix_main_bound (a:=a) hx0.le hh
    (show 0≤2*Real.log (x+h) by exact mul_nonneg (by norm_num) hLg0)
    (fun _ hn => dominated_log ha hx hh (Finset.mem_Ioc.mp hn).2)
  have hNe : U≠0 := hU.ne'
  have hdiv : (9*C*(x^2*L*Real.exp (-k*S)))/h≤9*C*(x*L*U) := by
    have hExp : Real.exp (-k*S)≤U^2 := by
      rw [show U^2=Real.exp (-(k/4)*S+(-(k/4)*S)) from ((Real.exp_add _ _).trans (by rw [sq])).symm]
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_nonneg hk (show 0≤S by linarith)]
    apply (div_le_iff₀ hh).mpr
    calc
      _ ≤ 9*C*(x^2*L*U^2) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hExp (by positivity)) (by positivity)
      _ = _ := by unfold h; ring
  have hsum : ‖principalRieszError a (x+h)‖+‖principalRieszError a x‖≤9*C*(x^2*L*Real.exp (-k*S)) := by
    change ‖principalRieszError a y‖+‖principalRieszError a x‖≤_
    change ‖principalRieszError a x‖≤C*(x^2*L*Real.exp (-k*S)) at hxB
    linarith only [hxB,hyB']
  have hlocal : (h+1)*(2*Real.log (x+h))≤8*(x*L*U) := by
    calc
      _ ≤ (2*h)*(4*L) := mul_le_mul (by linarith) (by linarith only [hLg2]) (by positivity)
        (by positivity)
      _ = _ := by unfold h; ring
  refine hres.trans ?_
  have hd := (div_le_div_of_nonneg_right hsum hh.le).trans hdiv
  have hadditional : h/2+1≤2*(x*L*U) := by
    have hH : h≤h*L := le_mul_of_one_le_right hh.le hL'
    have he : h*L=x*L*U := by unfold h; ring
    rw [he] at hH
    linarith
  change _ ≤ (9*C+10)*(x*L*U)
  linarith only [hd,hlocal,hadditional]

end GoldbachDot.HinzMitsuiPrincipalPerron

end

section
namespace GoldbachDot.HinzMitsuiPerronSlope
open Complex Metric Set Filter
open HinzRegularZetaGrowth HinzPrincipalPole HinzPrincipalTauberianBoundary
open HinzMitsuiUnweightedSector HinzMitsuiAngularContinuation HinzMitsuiNormGrouping
open HinzGoldenEulerBoundary HinzGoldenSlope HinzAngularDiskData HinzHorizontalZeroBound HinzAbelContinuation
open HinzPrincipalComplexSlope
open scoped Topology BigOperators Classical

theorem principal_complex_logderiv_upper_zero {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (y : ℝ) {x β : ℝ} (hx : 1<x) (hx2 : x≤2)
    (hβ : (9/10:ℝ)≤β) (hβ' : β≤1)
    (hzero : regularPrincipal ht hn hr ((β:ℂ)+I*(y:ℂ))=0) :
    -(logDeriv (angularL ht hn hr 0) ((x:ℂ)+I*(y:ℂ))).re ≤
      ((1:ℂ)/((x:ℂ)+I*(y:ℂ)-1)).re + principalError r s y-(x-β)⁻¹ := by
  let z := (x:ℂ)+I*(y:ℂ)
  let G := regularPrincipal ht hn hr
  let f (w : ℂ) := G (w+(2+I*(y:ℂ)))
  let X := x-2
  have hno (w : ℂ) (hw : -1<w.re) : f w≠0 := by
    apply regularPrincipal_nonzero_closed ht hn hr
    simp [mul_re]
    linarith
  have h0 : f 0≠0 := hno 0 (by norm_num)
  obtain ⟨S,hS,d,hd,hzeroS,he⟩ := horizontal_logderiv_data
    (principalDiskBound_ge_one r s y) (regularPrincipal_disk_analytic ht hn hr y)
    (fun _ hw => regularPrincipal_disk_bound ht hn hr y hw) h0 (fun w _ hw => hno w hw)
  have hX1 : |X|≤1 := by rw [abs_le]; dsimp [X]; constructor <;> linarith
  have hXr : -1<X := by dsimp [X]; linarith
  have hU := he X hX1 hXr
  have hnorm : Real.exp (-(∑' p : PS,(N p)^(-2:ℝ)))≤‖f 0‖ := by
    simpa [f,G] using regularPrincipal_center_lower ht hn hr y
  have hlog : Real.log (principalDiskBound r s y / ‖f 0‖) ≤
      Real.log (principalDiskBound r s y)+(∑' p : PS,(N p)^(-2:ℝ)) := by
    rw [Real.log_div (by linarith [principalDiskBound_ge_one r s y]) (norm_ne_zero_iff.mpr h0)]
    have hle := Real.log_le_log (Real.exp_pos _) hnorm
    rw [Real.log_exp] at hle
    linarith
  have hnon (a : ℂ) (ha : a∈S) : 0 ≤ (d a:ℝ)*(((X:ℂ)-a)⁻¹).re := by
    apply mul_nonneg (by exact_mod_cast (le_trans (by norm_num : (0:ℤ)≤1) (hd a ha)))
    rw [Complex.inv_re,sub_re,ofReal_re]
    exact div_nonneg (by linarith [(hS a ha).1]) (normSq_nonneg _)
  let b : ℂ := ((β-2:ℝ):ℂ)
  have hb0 : f b=0 := by
    change G (b+(2+I*(y:ℂ)))=0
    have he : b+(2+I*(y:ℂ))=(β:ℂ)+I*(y:ℂ) := by dsimp [b]; push_cast; ring
    rw [he]
    exact hzero
  have hbS : b∈S := hzeroS (β-2) (by linarith) (by linarith) hb0
  have hv : (((X:ℂ)-b)⁻¹).re=(x-β)⁻¹ := by
    rw [show (X:ℂ)-b=((x-β:ℝ):ℂ) by dsimp [X,b]; push_cast; ring,
      ←Complex.ofReal_inv,Complex.ofReal_re]
  have hLo : (x-β)⁻¹≤∑ a∈S,(d a:ℝ)*(((X:ℂ)-a)⁻¹).re := calc
    _ ≤ (d b:ℝ)*(x-β)⁻¹ := le_mul_of_one_le_left (inv_nonneg.mpr (by linarith)) (by exact_mod_cast hd b hbS)
    _ = (d b:ℝ)*(((X:ℂ)-b)⁻¹).re := by rw [hv]
    _ ≤ _ := Finset.single_le_sum hnon hbS
  have hh : -(logDeriv f (X:ℂ)).re ≤ principalError r s y-(x-β)⁻¹ := by
    unfold principalError
    have hh' := mul_le_mul_of_nonneg_left (add_le_add_left hlog 1) diskConstant_pos.le
    linarith only [hU,hh',hLo]
  have hz : 1<z.re := by simpa [z,mul_re] using hx
  have heq : (X:ℂ)+(2+I*(y:ℂ))=z := by dsimp [X,z]; push_cast; ring
  have hloc : z ∈ {u : ℂ | (1:ℝ)/2 < u.re} := by change (1:ℝ)/2<z.re; linarith
  have hdf := (regularPrincipal_holomorphic ht hn hr).differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hloc)
  have hshift : logDeriv f (X:ℂ)=logDeriv G z := by
    let α := fun w : ℂ => w+(2+I*(y:ℂ))
    have cal : α (X:ℂ)=z := heq
    have hA : HasDerivAt α 1 (X:ℂ) := (hasDerivAt_id _).add_const _
    change logDeriv (G ∘ α) (X:ℂ) = _
    rw [logDeriv_comp (by simpa only [cal] using hdf) hA.differentiableAt,cal,hA.deriv,mul_one]
  rw [hshift] at hh
  have hR := congrArg Complex.re (regularPrincipal_logderiv_agrees ht hn hr hz)
  simp only [neg_re,sub_re] at hR
  change -(logDeriv (angularL ht hn hr 0) z).re ≤ ((1:ℂ)/(z-1)).re+principalError r s y-(x-β)⁻¹
  linarith only [hR,hh]

end GoldbachDot.HinzMitsuiPerronSlope

end

section
namespace GoldbachDot.HinzMitsuiPerronSlope
open Complex Set Metric Filter
open HinzPrincipalPole HinzGoldenEulerBoundary HinzPrincipalTauberianBoundary
open scoped Topology Classical

 

theorem principal_pole_subtraction_closed {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) :
    ∃ ρ : ℝ, 0<ρ ∧ ρ≤1/4 ∧
      AnalyticOnNhd ℂ (fun z=>-logDeriv (regularPrincipal ht hn hr) z) (ball (1:ℂ) ρ) ∧
      ∀ z : ℂ, 1<z.re →
        -logDeriv (regularPrincipal ht hn hr) z =
          -logDeriv (angularL ht hn hr 0) z - 1/(z-1) := by
  let F := regularPrincipal ht hn hr
  have ho : IsOpen {z : ℂ | (1/2:ℝ)<z.re} := isOpen_lt continuous_const Complex.continuous_re
  have h1 : (1:ℂ)∈{z : ℂ | (1/2:ℝ)<z.re} := by norm_num
  have hcont : ContinuousAt F 1 := (regularPrincipal_holomorphic ht hn hr).continuousOn.continuousAt (ho.mem_nhds h1)
  have hNZ := hcont.eventually_ne (regularPrincipal_one ht hn hr)
  obtain ⟨ρ,hρ,hball⟩ := Metric.eventually_nhds_iff.mp hNZ
  let δ := min ρ (1/4)
  have hδ : 0<δ := lt_min hρ (by norm_num)
  have hδ' : δ≤1/4 := min_le_right _ _
  refine ⟨δ,hδ,hδ',?_,fun z hz=>regularPrincipal_logderiv_agrees ht hn hr hz⟩
  intro z hz
  have hzD : dist z 1<δ := hz
  have hzNorm : ‖z-1‖<δ := by simpa only [Complex.dist_eq] using hzD
  have hzRe : (1/2:ℝ)<z.re := by
    have hRe := (Complex.re_le_norm (1-z)).trans_lt (by rwa [norm_sub_rev])
    simp only [sub_re,one_re] at hRe
    linarith
  have hzNZ : F z≠0 := hball (hzD.trans_le (min_le_left _ _))
  have ha : AnalyticAt ℂ F z := (regularPrincipal_holomorphic ht hn hr).analyticOnNhd ho z hzRe
  exact (ha.deriv.div ha hzNZ).neg

noncomputable def principalKernel {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (z : ℂ) : ℂ := -logDeriv (regularPrincipal ht hn hr) z+1/(z-1)

theorem principalKernel_right {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {z : ℂ} (hz : 1<z.re) :
    principalKernel ht hn hr z = -logDeriv (angularL ht hn hr 0) z := by
  unfold principalKernel
  rw [regularPrincipal_logderiv_agrees ht hn hr hz,sub_add_cancel]

 


theorem principalKernel_residue_local {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) :
    ∃ G : ℂ→ℂ, AnalyticAt ℂ G 1 ∧ G 1=1 ∧
      ∀ z : ℂ, z≠1 → G z=(z-1)*principalKernel ht hn hr z := by
  obtain ⟨ρ,hρ,_,hA,_⟩ := principal_pole_subtraction_closed ht hn hr
  let H : ℂ→ℂ := fun z=>-logDeriv (regularPrincipal ht hn hr) z
  let G : ℂ→ℂ := fun z=>1+(z-1)*H z
  have hA₁ : AnalyticAt ℂ H 1 := hA 1 (mem_ball_self hρ)
  have hlin : AnalyticAt ℂ (fun z : ℂ=>z-1) 1 := analyticAt_id.sub analyticAt_const
  have hG : AnalyticAt ℂ G 1 := analyticAt_const.add (hlin.mul hA₁)
  refine ⟨G,hG,by simp [G],?_⟩
  intro z hz
  unfold G H principalKernel
  rw [mul_add,mul_one_div_cancel (sub_ne_zero.mpr hz),add_comm]

end GoldbachDot.HinzMitsuiPerronSlope

end

section
namespace GoldbachDot.HinzMitsuiPerronSlope
open Complex Set Metric Filter Real
open HinzPrincipalPole HinzGoldenEulerBoundary HinzGoldenSlope HinzPrincipalTauberianBoundary
  HinzPrincipalComplexSlope HinzMitsuiRealQuadraticStrip
open scoped Topology Classical

set_option maxHeartbeats 900000 in
noncomputable def principalStripError (r s y : ℝ) : ℝ :=
  1+3*principalError r s 0+4*principalError r s y+principalError r s (2*y)

set_option maxHeartbeats 900000 in
theorem principalStripError_ge_one (r s y : ℝ) : 1≤principalStripError r s y := by
  unfold principalStripError
  linarith [principal_error_nonneg r s 0,principal_error_nonneg r s y,principal_error_nonneg r s (2*y)]

set_option maxHeartbeats 900000 in
theorem pole_tenth_bound {η y : ℝ} (hη : 0<η) (hy : 3*η≤|y|) :
    ((((η:ℂ)+I*(y:ℂ))⁻¹).re)≤(1/10:ℝ)/η := by
  have hy2 : (3*η)^2≤y^2 := by
    rw [←sq_abs y]
    exact pow_le_pow_left₀ (by positivity) hy _
  have he : ((((η:ℂ)+I*(y:ℂ))⁻¹).re)=η/(η^2+y^2) := by
    rw [Complex.inv_re,Complex.normSq_apply]
    simp only [add_re,add_im,ofReal_re,ofReal_im,mul_re,mul_im,I_re,I_im,zero_mul,one_mul,
      zero_add,sub_zero,add_zero]
    ring_nf
  rw [he]
  apply (div_le_div_iff₀ (by positivity) hη).mpr
  nlinarith

 

set_option maxHeartbeats 900000 in
theorem regularPrincipal_zero_free_strip {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) :
    ∃ δ : ℝ, 0<δ ∧ ∀ β y : ℝ, 1-δ/principalStripError r s y≤β →
      regularPrincipal ht hn hr ((β:ℂ)+I*(y:ℂ))≠0 := by
  let F := regularPrincipal ht hn hr
  have hU : IsOpen {z : ℂ | (1/2:ℝ)<z.re} := isOpen_lt continuous_const Complex.continuous_re
  have h1 : (1:ℂ)∈{z : ℂ | (1/2:ℝ)<z.re} := by norm_num
  have hcont : ContinuousAt F 1 := (regularPrincipal_holomorphic ht hn hr).continuousOn.continuousAt (hU.mem_nhds h1)
  obtain ⟨ρ,hρ,hball⟩ := Metric.eventually_nhds_iff.mp
    (hcont.eventually_ne (regularPrincipal_one ht hn hr))
  let d := min (1/32:ℝ) (ρ/8)
  have hd : 0<d := lt_min (by norm_num) (by positivity)
  have hds : d≤1/32 := min_le_left _ _
  have hdρ : d≤ρ/8 := min_le_right _ _
  refine ⟨d/8,by positivity,?_⟩
  intro β y hβ hzero
  by_cases hβr : 1≤β
  · apply regularPrincipal_nonzero_closed ht hn hr (z:=(β:ℂ)+I*(y:ℂ))
      (by simpa [mul_re] using hβr) hzero
  have hβ' : β≤1 := (lt_of_not_ge hβr).le
  let M := principalStripError r s y
  have hM : 1≤M := principalStripError_ge_one r s y
  have hMp : 0<M := zero_lt_one.trans_le hM
  let η := d/M
  have hη : 0<η := div_pos hd hMp
  have hηd : η≤d := div_le_self hd.le hM
  have hηM : η*M=d := div_mul_cancel₀ _ hMp.ne'
  have hβη : 1-η/8≤β := by
    change 1-(d/8)/M≤β at hβ
    rwa [show (d/8)/M=η/8 by unfold η; ring] at hβ
  by_cases hy : |y|≤ρ/2
  · apply hball (y:=((β:ℂ)+I*(y:ℂ))) ?_ hzero
    rw [Complex.dist_eq,show (β:ℂ)+I*(y:ℂ)-1=((β-1:ℝ):ℂ)+I*(y:ℂ) by push_cast; ring]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul,norm_I,one_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonpos (by linarith : β-1≤0)]
    linarith
  · have hy₀ : 3*η≤|y| := by linarith
    have hy₂ : 3*η≤|2*y| := by
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith
    let x := 1+η
    have hx : 1<x := by dsimp [x]; linarith
    have hx2 : x≤2 := by dsimp [x]; linarith
    have hβ'' : (9/10:ℝ)≤β := by linarith
    have hP0 := principal_complex_logderiv_upper ht hn hr 0 hx hx2
    simp only [ofReal_zero,mul_zero,add_zero] at hP0
    rw [show (x:ℂ)-1=(η:ℂ) by unfold x; push_cast; ring,one_div,
      ←Complex.ofReal_inv,Complex.ofReal_re] at hP0
    have hP1 := principal_complex_logderiv_upper_zero ht hn hr y hx hx2 hβ'' hβ' hzero
    rw [show (x:ℂ)+I*(y:ℂ)-1=(η:ℂ)+I*(y:ℂ) by unfold x; push_cast; ring,one_div] at hP1
    have hP2 := principal_complex_logderiv_upper ht hn hr (2*y) hx hx2
    rw [show (x:ℂ)+I*((2*y:ℝ):ℂ)-1=(η:ℂ)+I*((2*y:ℝ):ℂ) by unfold x; push_cast; ring,
      one_div] at hP2
    have hS := angularL_logDeriv_three_four_one ht hn hr 0 hx y
    rw [mul_zero] at hS
    have hS' : 3*(logDeriv (angularL ht hn hr 0) (x:ℂ)).re+
        4*(logDeriv (angularL ht hn hr 0) ((x:ℂ)+I*(y:ℂ))).re+
        (logDeriv (angularL ht hn hr 0) ((x:ℂ)+I*((2*y:ℝ):ℂ))).re≤0 := by
      rw [show (x:ℂ)+I*((2*y:ℝ):ℂ)=(x:ℂ)+2*I*(y:ℂ) by push_cast; ring]
      exact hS
    have hE : 3*principalError r s 0+4*principalError r s y+principalError r s (2*y) ≤
        (1/32:ℝ)/η := by
      apply (le_div_iff₀ hη).mpr
      have hEE : 3*principalError r s 0+4*principalError r s y+principalError r s (2*y)≤M := by
        unfold M principalStripError; linarith
      have hh := mul_le_mul_of_nonneg_left hEE hη.le
      rw [hηM] at hh
      simpa only [mul_comm] using hh.trans hds
    have hUp : 4*(x-β)⁻¹≤3*η⁻¹+5*((1/10:ℝ)/η)+(1/32:ℝ)/η := by
      linarith only [hP0,hP1,hP2,hS',hE,pole_tenth_bound hη hy₀,pole_tenth_bound hη hy₂]
    have hxβ : 0<x-β := by linarith
    have hxβ' : x-β≤(9/8:ℝ)*η := by unfold x; linarith
    have hLo : (32/9:ℝ)/η≤4*(x-β)⁻¹ := by
      calc
        _ = 4*((9/8:ℝ)*η)⁻¹ := by rw [mul_inv]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left ((inv_le_inv₀ (by positivity) hxβ).mpr hxβ') (by norm_num)
    have hB : (32/9:ℝ)/η≤(113/32:ℝ)/η := by
      convert hLo.trans hUp using 1 <;> ring
    exact (not_le_of_gt (show (113/32:ℝ)<32/9 by norm_num)) ((div_le_div_iff_of_pos_right hη).mp hB)

end GoldbachDot.HinzMitsuiPerronSlope

end

section
namespace GoldbachDot.HinzMitsuiPerronSlope
open Complex Metric Set Filter
open HinzWeightedDiskData HinzFiniteSlope HinzGoldenSlope
open HinzPrincipalPole HinzPrincipalComplexSlope HinzMitsuiRealQuadraticStrip
open scoped Classical Topology

 

theorem principal_regular_logderiv_on_band {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {T η x y : ℝ} (hη : 0<η) (hη' : η≤1/8)
    (hx : 1-η≤x) (hx' : x≤2) (hy : |y|≤T)
    (hband : ∀ u : ℂ, |u.im|≤T+2 → 1-2*η≤u.re → (regularPrincipal ht hn hr) u≠0) :
    ‖logDeriv (regularPrincipal ht hn hr) ((x:ℂ)+I*(y:ℂ))‖ ≤
      slopeConstant η*(Real.log (principalDiskBound r s y)+(∑' p : PS,(N p)^(-2:ℝ))+1) := by
  let f := fun a : ℂ=> regularPrincipal ht hn hr (a+(2+I*(y:ℂ)))
  let X : ℂ := ((x-2:ℝ):ℂ)
  let z := (x:ℂ)+I*(y:ℂ)
  have hX : ‖X‖≤9/8 := by
    unfold X
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hx')]
    linarith
  have heq : X+(2+I*(y:ℂ))=z := by unfold X z; push_cast; ring
  have hZ : (1:ℝ)/2<z.re := by
    dsimp [z]
    simp only [Complex.add_re,ofReal_re,mul_re,I_re,I_im,ofReal_im,zero_mul,one_mul,sub_zero,add_zero]
    linarith
  have hXnz : f X≠0 := by
    change (regularPrincipal ht hn hr) (X+(2+I*(y:ℂ)))≠0
    rw [heq]
    apply hband
    · simp only [z,Complex.add_im,ofReal_im,mul_im,I_re,I_im,ofReal_re,zero_mul,one_mul,zero_add]
      linarith
    · simp only [z,Complex.add_re,ofReal_re,mul_re,I_re,I_im,ofReal_im,zero_mul,one_mul,sub_zero,add_zero]
      linarith
  have hgap (a : ℂ) (ha : a∈ball (0:ℂ) (13/10)) (haz : f a=0) : η≤‖X-a‖ := by
    let u := a+(2+I*(y:ℂ))
    have haN := mem_ball_zero_iff.mp ha
    have him : |u.im|≤T+2 := by
      have hu : u.im=a.im+y := by simp [u,mul_im]
      rw [hu]
      exact (abs_add_le _ _).trans (by linarith [Complex.abs_im_le_norm a])
    have hre : u.re<1-2*η := by
      by_contra! h
      exact hband u him h haz
    have hu : u.re=a.re+2 := by simp [u,mul_re]
    have hRe : η≤(X-a).re := by
      dsimp [X]
      linarith
    exact hRe.trans (Complex.re_le_norm _)
  have hnorm : Real.exp (-(∑' p : PS,(N p)^(-2:ℝ)))≤‖f 0‖ := by
    simpa [f] using regularPrincipal_center_lower ht hn hr y
  have h0' : f 0≠0 := norm_pos_iff.mp ((Real.exp_pos _).trans_le hnorm)
  have hB := principalDiskBound_ge_one r s y
  have hSl := disk_logderiv_abs hB hη (regularPrincipal_disk_analytic ht hn hr y)
    (fun w hw=>regularPrincipal_disk_bound ht hn hr y hw) h0' hX hXnz hgap
  have hlog : Real.log (principalDiskBound r s y / ‖f 0‖)≤
      Real.log (principalDiskBound r s y)+(∑' p : PS,(N p)^(-2:ℝ)) := by
    rw [Real.log_div (zero_lt_one.trans_le hB).ne' (norm_ne_zero_iff.mpr h0')]
    have hh := Real.log_le_log (Real.exp_pos _) hnorm
    rw [Real.log_exp] at hh
    linarith
  have hdf := (regularPrincipal_holomorphic ht hn hr).differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show z∈{u : ℂ | (1:ℝ)/2<u.re} from hZ))
  have hshift : logDeriv f X=logDeriv (regularPrincipal ht hn hr) z := by
    let α := fun a : ℂ=>a+(2+I*(y:ℂ))
    have cal : α X=z := heq
    have hA : HasDerivAt α 1 X := (hasDerivAt_id _).add_const _
    change logDeriv ((regularPrincipal ht hn hr) ∘ α) X=_
    rw [logDeriv_comp (by simpa only [cal] using hdf) hA.differentiableAt,cal,hA.deriv,mul_one]
  rw [hshift] at hSl
  exact hSl.trans (mul_le_mul_of_nonneg_left (by linarith) (slopeConstant_pos hη).le)

end GoldbachDot.HinzMitsuiPerronSlope

end
