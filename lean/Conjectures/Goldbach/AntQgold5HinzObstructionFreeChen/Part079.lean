import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part078
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part062
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part077
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part025

section
namespace GoldbachDot.HinzMitsuiPerronSlope
open Complex Set Metric Filter Real
open HinzPrincipalPole HinzPrincipalComplexSlope HinzMitsuiRealQuadraticStrip HinzGoldenSlope
open scoped Classical Topology

set_option maxHeartbeats 1000000 in
theorem principalStripError_mono_height (r s : ℝ) {y H : ℝ} (hH : 0≤H) (hy : |y|≤H) :
    principalStripError r s y≤principalStripError r s H := by
  have hy2 : |2*y|≤2*H := by rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]; linarith
  unfold principalStripError
  linarith [principalError_mono_height r s hH hy,
    principalError_mono_height r s (by linarith : 0≤2*H) hy2]

set_option maxHeartbeats 1000000 in
theorem principalStripError_log_envelope (r s y : ℝ) :
    principalStripError r s y≤1+8*HinzHorizontalZeroBound.diskConstant*commonLog r s 1 0 y := by
  let P := HinzHorizontalZeroBound.diskConstant*commonLog r s 1 0 y
  have h0 : principalError r s 0≤P :=
    principalError_log_envelope (by norm_num) (by simp)
  have h1 : principalError r s y≤P :=
    principalError_log_envelope (by norm_num) (by linarith [abs_nonneg y])
  have h2 : principalError r s (2*y)≤P :=
    principalError_log_envelope (by norm_num) (by simp [abs_mul])
  unfold principalStripError
  rw [show 8*HinzHorizontalZeroBound.diskConstant*commonLog r s 1 0 y=8*P by unfold P; ring]
  linarith

 



set_option maxHeartbeats 1000000 in
theorem principal_regular_perron_polylog {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) :
    ∃ k K : ℝ, 0<k ∧ 0<K ∧
      ∀ L x y : ℝ, 1≤L →
        1-k/Real.sqrt L≤x → x≤1+1/L → |y|≤Real.exp (Real.sqrt L) →
        regularPrincipal ht hn hr ((x:ℂ)+I*(y:ℂ))≠0 ∧
        DifferentiableAt ℂ (logDeriv (regularPrincipal ht hn hr)) ((x:ℂ)+I*(y:ℂ)) ∧
        ‖logDeriv (regularPrincipal ht hn hr) ((x:ℂ)+I*(y:ℂ))‖≤K*L := by
  obtain ⟨δ,hδ,hStrip⟩ := regularPrincipal_zero_free_strip ht hn hr
  let P := polylogEnvelopeConstant r s 0
  have hP : 0<P := polylogEnvelopeConstant_pos r s (B:=0) le_rfl
  let A := 1+8*HinzHorizontalZeroBound.diskConstant*P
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
  intro L x y hL hx hx' hy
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
  have hlog : commonLog r s 1 0 (T+2)≤P*S := by
    exact commonLog_polylog_cutoff (B:=0) le_rfl hL le_rfl (by simp) (by simp)
  have hEr : principalStripError r s (T+2)≤A*S := by
    refine (principalStripError_log_envelope r s (T+2)).trans ?_
    have hh := mul_le_mul_of_nonneg_left hlog
      (show 0≤8*HinzHorizontalZeroBound.diskConstant by positivity [HinzHorizontalZeroBound.diskConstant_pos])
    unfold A
    nlinarith only [hh,hS1]
  have hEpos : 0<principalStripError r s (T+2) :=
    zero_lt_one.trans_le (principalStripError_ge_one r s (T+2))
  have hWidth : 2*η≤δ/principalStripError r s (T+2) := by
    apply (le_div_iff₀ hEpos).mpr
    calc
      _ ≤ 2*η*(A*S) := mul_le_mul_of_nonneg_left hEr (by positivity)
      _ = k*(2*A) := by
        have he := congrArg (fun z : ℝ=>z*(2*A)) hηS
        convert he using 1 <;> ring
      _ ≤ _ := (le_div_iff₀ (by positivity)).mp hkδ
  have hband (u : ℂ) (hu : |u.im|≤T+2) (hu' : 1-2*η≤u.re) :
      regularPrincipal ht hn hr u≠0 := by
    have he := principalStripError_mono_height r s (by linarith : 0≤T+2) hu
    have hPos := zero_lt_one.trans_le (principalStripError_ge_one r s u.im)
    have hW := hWidth.trans (div_le_div_of_nonneg_left hδ.le hPos he)
    have hh := hStrip u.re u.im (by linarith only [hW,hu'])
    rw [show (u.re:ℂ)+I*(u.im:ℂ)=u by apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]] at hh
    exact hh
  have hslope := principal_regular_logderiv_on_band ht hn hr hη hηs hx hx2 hy hband
  let z := (x:ℂ)+I*(y:ℂ)
  have hzRe : z.re=x := by simp [z,mul_re]
  have hzIm : z.im=y := by simp [z,mul_im]
  have hNZ : regularPrincipal ht hn hr z≠0 := hband z (by rw [hzIm]; linarith) (by rw [hzRe]; linarith)
  have hz : (1:ℝ)/2<z.re := by rw [hzRe]; change 1-η≤x at hx; linarith
  refine ⟨hNZ,logDeriv_differentiableAt_of_halfplane (regularPrincipal_holomorphic ht hn hr) hz hNZ,?_⟩
  have hLg : Real.log (principalDiskBound r s y)+(∑' p : PS,(N p)^(-2:ℝ))+1≤P*S := by
    have hT2 : |y|≤2*|T+2| := by rw [abs_of_nonneg (show 0≤T+2 by linarith)]; linarith
    exact (raw_log_of_disk_envelope (m:=1) (t:=0) (by norm_num)
      (zero_lt_one.trans_le (principalDiskBound_ge_one r s y))
      (principal_modeSize (by norm_num) hT2)).trans hlog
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
  have hLp : 0≤Real.log (principalDiskBound r s y)+(∑' p : PS,(N p)^(-2:ℝ))+1 := by
    have h := Real.log_nonneg (principalDiskBound_ge_one r s y)
    have hh : 0≤(∑' p : PS,(N p)^(-2:ℝ)) :=
      tsum_nonneg (fun p=>Real.rpow_nonneg (by linarith [N_ge_two p]) _)
    linarith
  refine hslope.trans ((mul_le_mul hSc hLg hLp
    (by have h := inv_nonneg.mpr hk.le; positivity)).trans_eq ?_)
  unfold K
  have hp : S*S=L := Real.mul_self_sqrt (zero_le_one.trans hL)
  nlinarith only [congrArg (fun z : ℝ=>((2000+(14+k⁻¹)/J)*P)*z) hp]

end GoldbachDot.HinzMitsuiPerronSlope

end

section
namespace GoldbachDot.HinzMitsuiPrincipalPerron
open Complex Set
open HinzPrincipalMangoldt HinzPrincipalComplexSlope HinzAngularIdealPNT
open HinzPerronRightMass HinzPerronRectangle HinzPerronSmoothedBound
  HinzPerronCutoffAlgebra HinzRieszPerronKernel HinzPerronUnsmoothing

open HinzPerronCutoff HinzMitsuiPerronSlope HinzPrincipalPole HinzPrincipalTauberianBoundary

set_option maxHeartbeats 1400000 in
theorem principal_cutoff_smoothed {r s X k K : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (hX : 1≤X) (hL : 1≤Real.log X) (hk : 0≤k) (hk' : k≤1/8)
    (hK : 0≤K) {a : ℕ→ℂ} (ha0 : a 0=0)
    (ha : ∀ n,‖a n‖≤mangoldtCoeff n) {G : ℂ→ℂ}
    (hf : DifferentiableOn ℂ G (box (1-k/Real.sqrt (Real.log X)) (1+1/Real.log X)
      (Real.exp (Real.sqrt (Real.log X)))))
    (hG : ∀ z∈box (1-k/Real.sqrt (Real.log X)) (1+1/Real.log X)
      (Real.exp (Real.sqrt (Real.log X))),‖G z‖≤K*Real.log X)
    (hAgree : ∀ z : ℂ,1<z.re → G z=LSeries a z-purePole z) :
    let E := |principalError r s 0|
    let C := (4*K*kernelMass+16*K*Real.exp 1+2*Real.exp 1*(1+E))/(2*Real.pi)
    ‖principalRieszError a X‖≤ (2*C)*(X^2*Real.log X*Real.exp (-k*Real.sqrt (Real.log X))) := by
  let L := Real.log X
  let S := Real.sqrt L
  let b := 1-k/S
  let c := 1+1/L
  let T := Real.exp S
  let E := |principalError r s 0|
  let C := (4*K*kernelMass+16*K*Real.exp 1+2*Real.exp 1*(1+E))/(2*Real.pi)
  have hX0 := zero_lt_one.trans_le hX
  have hL0 : 0<L := by dsimp [L]; linarith
  have hS1 : 1≤S := Real.one_le_sqrt.mpr hL
  have hS0 : 0<S := by linarith
  have hs₁ : 0≤k/S := div_nonneg hk hS0.le
  have hs₂ : k/S≤1/8 := (div_le_iff₀ hS0).mpr (by linarith)
  have hLc : 0<1/L := by positivity
  have hLc' : 1/L≤1 := (div_le_iff₀ hL0).mpr (by dsimp [L]; linarith)
  have hb : (1/2:ℝ)≤b := by unfold b; linarith
  have hc : 1<c := by unfold c; linarith
  have hc2 : c≤2 := by unfold c; linarith
  have hbc : b≤c := by unfold b c; linarith
  have hT : 0<T := Real.exp_pos _
  have hM : 0≤K*L := mul_nonneg hK hL0.le
  have hc' : 1<(c:ℂ).re := by simpa using hc
  have hw : DifferentiableOn ℂ (weighted X G) (box b c T) := by
    intro z hz
    have hz0 : 0<z.re := lt_of_lt_of_le (by norm_num) (hb.trans hz.1.1)
    have hz1 : z≠0 := by intro he; rw [he] at hz0; simpa using hz0
    have hz2 : z+1≠0 := by
      intro he
      have h := congrArg Complex.re he
      simp at h
      linarith
    have hP : DifferentiableAt ℂ (fun w : ℂ => (X:ℂ)^w) z :=
      differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hX0.ne'))
    have hQ : DifferentiableAt ℂ rieszKernel z :=
      (differentiableAt_const (c:=(1:ℂ))).div
        (differentiableAt_id.mul (differentiableAt_id.add_const 1)) (mul_ne_zero hz1 hz2)
    exact (hP.mul hQ).differentiableWithinAt.mul (hf z hz)
  have he : 1/(c-1)=L := by rw [show c-1=1/L by unfold c; ring,one_div_one_div]
  have haB : (∑' n,‖LSeries.term a (c:ℂ) n‖) ≤ L+E :=
    (right_mass_bound ht hn hr ha hc hc2).trans (by rw [he]; exact add_le_add_right (le_abs_self _) _)
  have hSm := smoothed_pole_bound hX hb hc hbc hT hM hw hG
    (fun y _ => hAgree _ (by simpa [Complex.mul_re] using hc)) (summable_of_dominated ha hc') ha0
  have hCut := cutoff_error (k:=k) (K:=K) (E:=E) hX0 hL hk hk' hK (abs_nonneg _)
  have haB' : (∑' n,‖LSeries.term a (c:ℂ) n‖)+1/(c-1)≤2*(L+E) := by
    rw [he]
    linarith [abs_nonneg (principalError r s 0)]
  have hLeft : 0≤4*(K*L)*X^b*kernelMass+8*(K*L)*X^c*(c-b)/(1+T^2) :=
    ( add_nonneg (by positivity [kernelMass_nonneg]) (by positivity [sub_nonneg.mpr hbc]))
  have hh : ‖(∑' n : ℕ,a n*rieszCut ((n:ℝ)/X))-(((X-1)^2/(2*X):ℝ):ℂ)‖ ≤
      (2*C)*(X*L*Real.exp (-k*S)) := by
    refine hSm.trans ?_
    calc
      _ ≤ (4*(K*L)*X^b*kernelMass+8*(K*L)*X^c*(c-b)/(1+T^2)+
        4*(X^c*(L+E))/T)/(2*Real.pi) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        refine add_le_add le_rfl ?_
        have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left haB' (by positivity : 0≤X^c)) (by norm_num : (0:ℝ)≤2)) hT.le
        convert hh using 1 <;> ring
      _ ≤ 2*((4*(K*L)*X^b*kernelMass+8*(K*L)*X^c*(c-b)/(1+T^2)+
        2*(X^c*(L+E))/T)/(2*Real.pi)) := by
        let U := 4*(K*L)*X^b*kernelMass+8*(K*L)*X^c*(c-b)/(1+T^2)
        let V := 2*(X^c*(L+E))/T
        have hh : 4*(X^c*(L+E))/T=2*V := by unfold V; ring
        have hU : 0≤U := hLeft
        change (U+4*(X^c*(L+E))/T)/(2*Real.pi)≤2*((U+V)/(2*Real.pi))
        rw [hh]
        calc
          _ ≤ (2*(U+V))/(2*Real.pi) := div_le_div_of_nonneg_right (by linarith) (by positivity)
          _ = _ := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hCut (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)
  have hEq : principalRieszError a X=(X:ℂ)*
      ((∑' n : ℕ,a n*rieszCut ((n:ℝ)/X))-(((X-1)^2/(2*X):ℝ):ℂ)) := by
    rw [principalRieszError,unscaled_eq_riesz ha0 hX0,mul_sub,←Complex.ofReal_mul]
    congr 1
    have hEq : X*((X-1)^2/(2*X))=(X-1)^2/2 := by field_simp [hX0.ne']
    rw [hEq]
  rw [hEq,norm_mul,Complex.norm_of_nonneg hX0.le]
  exact (mul_le_mul_of_nonneg_left hh hX0.le).trans_eq (by dsimp only [L,S,C,E]; ring)

end GoldbachDot.HinzMitsuiPrincipalPerron

end

section
namespace GoldbachDot.HinzMitsuiPrincipalPerron
open Complex Set
open HinzPerronUnsmoothing HinzPerronRectangle HinzPrincipalMangoldt
  HinzPrincipalComplexSlope HinzPrincipalPole HinzPrincipalTauberianBoundary
  HinzMitsuiPerronSlope
open scoped Topology

 


set_option maxHeartbeats 1200000 in
theorem principal_mangoldt_norm_rate {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) :
    ∃ k C : ℝ, 0<k ∧ 0<C ∧ ∀ x : ℝ, 1≤x → 1≤Real.log x →
      |(∑ n∈Finset.Icc 0 ⌊x⌋₊,mangoldtCoeff n)-x|≤
        C*(x*Real.log x*Real.exp (-k*Real.sqrt (Real.log x))) := by
  obtain ⟨k₀,K,hk₀,hK,hband⟩ := principal_regular_perron_polylog ht hn hr
  let k := min k₀ (1/8)
  let E := |principalError r s 0|
  let D := (4*K*kernelMass+16*K*Real.exp 1+2*Real.exp 1*(1+E))/(2*Real.pi)
  have hk : 0<k := lt_min hk₀ (by norm_num)
  have hk1 : k≤1/8 := min_le_right _ _
  have hk2 : k≤k₀ := min_le_left _ _
  have hD : 0≤D := by unfold D E; positivity [kernelMass_nonneg]
  refine ⟨k/4,9*(2*D)+10,by positivity,by positivity,?_⟩
  intro x hx hL
  let a : ℕ→ℂ := fun n=>(mangoldtCoeff n:ℂ)
  let G := fun z=>-logDeriv (regularPrincipal ht hn hr) z
  have ha0 : a 0=0 := by unfold a; rw [HinzIdealMertens.mangoldtCoeff_zero,ofReal_zero]
  have ha (n : ℕ) : ‖a n‖≤mangoldtCoeff n := by
    change ‖(mangoldtCoeff n:ℂ)‖≤_
    rw [Complex.norm_of_nonneg (mangoldtCoeff_nonneg n)]
  have hp : ‖dirichletPrefix a x-(x:ℂ)‖=|(∑ n∈Finset.Icc 0 ⌊x⌋₊,mangoldtCoeff n)-x| := by
    unfold dirichletPrefix a
    rw [←Complex.ofReal_sum,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  rw [←hp]
  apply prefix_main_rate ha hx hL hk.le hk1 (by positivity : 0≤2*D)
  intro y hy
  have hy1 : 1≤y := hx.trans hy.1
  have hlog : Real.log x≤Real.log y := Real.log_le_log (by linarith) hy.1
  have hLy : 1≤Real.log y := hL.trans hlog
  have hf z (hz : z∈box (1-k/Real.sqrt (Real.log y)) (1+1/Real.log y)
      (Real.exp (Real.sqrt (Real.log y)))) : DifferentiableAt ℂ G z ∧ ‖G z‖≤K*Real.log y := by
    have hS : 0<Real.sqrt (Real.log y) := by positivity
    have hre : 1-k₀/Real.sqrt (Real.log y)≤z.re :=
      (sub_le_sub_left (div_le_div_of_nonneg_right hk2 hS.le) 1).trans hz.1.1
    have him := abs_le.mpr hz.2
    have he : (z.re:ℂ)+I*(z.im:ℂ)=z := by
      apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
    obtain ⟨_,hDiff,hNorm⟩ := hband (Real.log y) z.re z.im hLy hre hz.1.2 him
    rw [he] at hDiff hNorm
    exact ⟨hDiff.neg,by simpa [G] using hNorm⟩
  exact principal_cutoff_smoothed ht hn hr hy1 hLy hk.le hk1 hK.le ha0 ha
    (fun z hz => (hf z hz).1.differentiableWithinAt) (fun z hz => (hf z hz).2)
    (fun z hz => by rw [show G z=-logDeriv (regularPrincipal ht hn hr) z from rfl,
      regularPrincipal_logderiv_agrees ht hn hr hz,principal_mangoldt_LSeries ht hn hr hz,purePole])

end GoldbachDot.HinzMitsuiPrincipalPerron

end

section
namespace GoldbachDot.HinzMitsuiPrincipalPerron
open HinzVaughan HinzDivisorMoment HinzSwitch HinzPrimePsiBridge

 
theorem principal_psi_norm_rate {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) :
    ∃ k C : ℝ, 0<k ∧ 0<C ∧ ∀ x : ℝ, 1≤x → 1≤Real.log x →
      |primeIdealPsi x-x|≤C*(x*Real.log x*Real.exp (-k*Real.sqrt (Real.log x))) := by
  obtain ⟨k,C,hk,hC,h⟩ := principal_mangoldt_norm_rate ht hn hr
  refine ⟨k,C,hk,hC,?_⟩
  intro x hx hL
  have hh := h x hx hL
  rwa [mangoldtCoeff_prefix_eq_primeIdealPsi (zero_le_one.trans hx)] at hh

 

theorem principal_theta_norm_rate {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) :
    ∃ k C : ℝ, 0<k ∧ 0<C ∧ ∀ x : ℝ, 1≤x → 1≤Real.log x →
      |primeIdealTheta x-x|≤C*(x*Real.log x*Real.exp (-k*Real.sqrt (Real.log x))) := by
  obtain ⟨k₀,C,hk₀,hC,hcount⟩ := principal_psi_norm_rate ht hn hr
  let k := min k₀ (1/2)
  have hk : 0<k := lt_min hk₀ (by norm_num)
  have hkk : k≤k₀ := min_le_left _ _
  have hk2 : k≤1/2 := min_le_right _ _
  refine ⟨k,C+4,hk,by positivity,?_⟩
  intro x hx hL
  let L := Real.log x
  let S := Real.sqrt L
  let U := Real.exp (-k*S)
  have hx0 : 0<x := by linarith
  have hL0 : 0≤L := by dsimp [L]; linarith
  have hS1 : 1≤S := Real.one_le_sqrt.mpr hL
  have hS2 : S^2=L := Real.sq_sqrt hL0
  have hSL : S≤L := by nlinarith [mul_nonneg (show 0≤S-1 by linarith) (show 0≤S by linarith)]
  have hp := hcount x hx hL
  have hp' : |primeIdealPsi x-x|≤C*(x*L*U) := hp.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by nlinarith only [mul_nonneg (sub_nonneg.mpr hkk) (show 0≤S by linarith)])) (by positivity)) hC.le)
  have hR : Real.sqrt x≤x*U := by
    have h := Real.exp_le_exp.mpr (show (1/2:ℝ)*L≤L+(-k*S) by
      have h' := mul_le_mul_of_nonneg_right hk2 (show 0≤S by linarith)
      linarith)
    rw [Real.exp_add,show Real.exp L=x from Real.exp_log hx0] at h
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hx0]
    change Real.exp (L*(1/2))≤x*U; rw [mul_comm L]; exact h
  have hP := primeIdealPsi_theta_error ht hn hr hx
  have hE : (3*Real.sqrt x+1)*Real.log x≤4*(x*L*U) := by
    have h1 : 1≤Real.sqrt x := Real.one_le_sqrt.mpr hx
    calc
      _ ≤ (4*(x*U))*L := mul_le_mul_of_nonneg_right (by linarith) hL0
      _ = _ := by ring
  calc
    _ = |(primeIdealPsi x-x)-(primeIdealPsi x-primeIdealTheta x)| := by congr 1; ring
    _ ≤ |primeIdealPsi x-x|+|primeIdealPsi x-primeIdealTheta x| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_of_nonneg hP.1]
      exact (add_le_add hp' (hP.2.trans hE)).trans_eq (by ring)

end GoldbachDot.HinzMitsuiPrincipalPerron

end

section
namespace GoldbachDot.HinzMitsuiPrincipalPerron
open Filter HinzSwitch HinzMitsuiPerronSlope

 

theorem principal_theta_norm_decay {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) :
    ∃ k : ℝ, 0<k ∧ ∀ᶠ x : ℝ in atTop,
      |primeIdealTheta x-x|≤x*Real.exp (-k*Real.sqrt (Real.log x)) := by
  obtain ⟨k,C,hk,_,hθ⟩ := principal_theta_norm_rate ht hn hr
  refine ⟨k/2,by positivity,?_⟩
  have hL : ∀ᶠ x : ℝ in atTop, 1≤Real.log x :=
    (Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1))
  filter_upwards [eventually_ge_atTop (1:ℝ),hL,
    polylog_stretched_exp_absorb (1:ℝ) C (show k/2<k by linarith)] with x hx hLx hE
  rw [Real.rpow_one] at hE
  refine (hθ x hx hLx).trans ?_
  convert mul_le_mul_of_nonneg_left hE (zero_le_one.trans hx) using 1 <;> ring

end GoldbachDot.HinzMitsuiPrincipalPerron

end
