import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part060
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part048
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part021
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part025
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part044
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

section
namespace GoldbachDot.HinzPerronRightMass
open Complex Set Filter
open HinzAngularIdealPNT HinzPrincipalMangoldt HinzPrincipalComplexSlope HinzGoldenEuler
  HinzPrimeNormArithmetic

theorem dominated_log {a : ℕ→ℂ} (ha : ∀ n, ‖a n‖≤mangoldtCoeff n)
    {x h : ℝ} (hx : 1≤x) (hh : 0<h) {n : ℕ} (hn : n≤⌊x+h⌋₊) :
    ‖a n‖≤2*Real.log (x+h) := by
  have hx' : 1≤x+h := by linarith
  rcases eq_or_ne n 0 with rfl | hn0
  · have hm : mangoldtCoeff 0=0 := HinzIdealMertens.mangoldtCoeff_zero
    exact (ha 0).trans (by rw [hm]; positivity [Real.log_nonneg hx'])
  · have hN : (n:ℝ)≤x+h := (Nat.le_floor_iff (by linarith)).mp hn
    exact (ha n).trans ((mangoldtCoeff_le_two_vonMangoldt n).trans
      (mul_le_mul_of_nonneg_left (ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn0) hN)) (by norm_num)))

theorem right_mass_bound {r s c : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {a : ℕ→ℂ} (ha : ∀ n, ‖a n‖≤mangoldtCoeff n) (hc : 1<c) (hc2 : c≤2) :
    (∑' n, ‖LSeries.term a (c:ℂ) n‖) ≤ 1/(c-1)+principalError r s 0 := by
  let f : ℕ→ℂ := fun n => (mangoldtCoeff n:ℂ)
  let q : ℕ→ℝ := fun n => ‖LSeries.term f (c:ℂ) n‖
  have hf : ∀ n, ‖f n‖≤mangoldtCoeff n := by
    intro n
    rw [show f n=(mangoldtCoeff n:ℂ) by rfl,Complex.norm_of_nonneg (mangoldtCoeff_nonneg n)]
  have hc' : 1<(c:ℂ).re := by simpa using hc
  have hSa : Summable (fun n => ‖LSeries.term a (c:ℂ) n‖) :=
    summable_norm_iff.mpr (summable_of_dominated ha hc')
  have hSf : Summable q := summable_norm_iff.mpr (summable_of_dominated hf hc')
  have hQ (n : ℕ) : (q n:ℂ)=LSeries.term f (c:ℂ) n := by
    by_cases h : n=0
    · subst n
      simp [q]
    · have hR : (0:ℝ)≤n := Nat.cast_nonneg _
      have he : LSeries.term f (c:ℂ) n =
          ((mangoldtCoeff n/(n:ℝ)^c:ℝ):ℂ) := by
        rw [LSeries.term_of_ne_zero h, Complex.ofReal_div, Complex.ofReal_cpow hR, Complex.ofReal_natCast]
      rw [show q n=‖LSeries.term f (c:ℂ) n‖ by rfl,he,Complex.norm_of_nonneg (div_nonneg (mangoldtCoeff_nonneg n) (Real.rpow_nonneg hR _))]
  have hLs : Complex.ofReal (∑' n,q n)=LSeries f (c:ℂ) := by
    rw [Complex.ofReal_tsum,LSeries]
    exact tsum_congr hQ
  have hSlope := principal_complex_logderiv_upper ht hn hr 0 hc hc2
  simp only [Complex.ofReal_zero,mul_zero,add_zero] at hSlope
  have he : (((1:ℝ)/(c-1):ℝ):ℂ) = (1:ℂ)/((c:ℂ)-1) := by push_cast; rfl
  rw [←he,Complex.ofReal_re] at hSlope
  have hCoeff := principal_mangoldt_LSeries ht hn hr hc'
  have hS : (∑' n,q n) ≤ 1/(c-1)+principalError r s 0 := by
    have e := congrArg Complex.re (hCoeff.trans hLs.symm)
    simp only [Complex.neg_re,Complex.ofReal_re] at e
    rw [←e]
    exact hSlope
  refine (hSa.tsum_le_tsum (fun n => LSeries.norm_term_le _ (show ‖a n‖≤‖f n‖ from ?_)) hSf).trans hS
  rw [show f n=(mangoldtCoeff n:ℂ) by rfl,Complex.norm_of_nonneg (mangoldtCoeff_nonneg n)]
  exact ha n

end GoldbachDot.HinzPerronRightMass

end

section
namespace GoldbachDot.HinzPerronCutoff
open Complex Set
open HinzPrincipalMangoldt HinzPrincipalComplexSlope HinzAngularIdealPNT
open HinzPerronRightMass HinzPerronRectangle HinzPerronSmoothedBound
  HinzPerronCutoffAlgebra HinzRieszPerronKernel HinzPerronUnsmoothing

 


theorem cutoff_smoothed {r s X k K : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    (hX : 1≤X) (hL : 1≤Real.log X) (hk : 0≤k) (hk' : k≤1/8)
    (hK : 0≤K) {a : ℕ→ℂ} (ha0 : a 0=0)
    (ha : ∀ n,‖a n‖≤mangoldtCoeff n) {G : ℂ→ℂ}
    (hf : DifferentiableOn ℂ G (box (1-k/Real.sqrt (Real.log X)) (1+1/Real.log X)
      (Real.exp (Real.sqrt (Real.log X)))))
    (hG : ∀ z∈box (1-k/Real.sqrt (Real.log X)) (1+1/Real.log X)
      (Real.exp (Real.sqrt (Real.log X))),‖G z‖≤K*Real.log X)
    (hAgree : ∀ z : ℂ,1<z.re → G z=LSeries a z) :
    let E := |principalError r s 0|
    let C := (4*K*kernelMass+16*K*Real.exp 1+2*Real.exp 1*(1+E))/(2*Real.pi)
    ‖unscaled a X‖≤ C*(X^2*Real.log X*Real.exp (-k*Real.sqrt (Real.log X))) := by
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
  have hSm := smoothed_bound_of_rectangle hX hb hc.le hbc hT hM hw hG
    (fun y _ => hAgree _ (by simpa using hc)) (summable_of_dominated ha hc') ha0
  have hCut := cutoff_error (k:=k) (K:=K) (E:=E) hX0 hL hk hk' hK (abs_nonneg _)
  have hh : ‖∑' n : ℕ,a n*rieszCut ((n:ℝ)/X)‖ ≤ C*(X*L*Real.exp (-k*S)) := by
    refine hSm.trans ((div_le_div_of_nonneg_right ?_ (by positivity : 0≤2*Real.pi)).trans hCut)
    apply add_le_add_right
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left haB (by positivity)) (by norm_num)) hT.le
  rw [unscaled_eq_riesz ha0 hX0,norm_mul,Complex.norm_of_nonneg hX0.le]
  exact (mul_le_mul_of_nonneg_left hh hX0.le).trans_eq (by dsimp only [L,S,C,E]; ring)

end GoldbachDot.HinzPerronCutoff

end

section
namespace GoldbachDot.HinzPerronUnsmoothRate
open HinzPrincipalMangoldt HinzPerronRightMass HinzPerronUnsmoothing

 

theorem prefix_rate {a : ℕ→ℂ} (ha : ∀ n,‖a n‖≤mangoldtCoeff n)
    {x k C : ℝ} (hx : 1≤x) (hL : 1≤Real.log x) (hk : 0≤k) (hk' : k≤1/8) (hC : 0≤C)
    (hs : ∀ y ∈ Set.Icc x (2*x), ‖unscaled a y‖≤
      C*(y^2*Real.log y*Real.exp (-k*Real.sqrt (Real.log y)))) :
    ‖dirichletPrefix a x‖≤(9*C+8)*(x*Real.log x*Real.exp (-(k/4)*Real.sqrt (Real.log x))) := by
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
  have hyB' : ‖unscaled a y‖≤8*C*(x^2*L*Real.exp (-k*S)) := by
    have hySq : y^2≤(2*x)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hY2) (show 0≤2*x+y by positivity)]
    calc
      _ ≤ C*((2*x)^2*(2*L)*Real.exp (-k*S)) := hyB.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul hySq hLg2 hLg0 (sq_nonneg _)) hdec (by positivity) (by positivity)) hC)
      _ = _ := by ring
  have hres := coeff_prefix_bound_of_unscaled (a:=a) hx0.le hh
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
  have hsum : ‖unscaled a (x+h)‖+‖unscaled a x‖≤9*C*(x^2*L*Real.exp (-k*S)) := by
    change ‖unscaled a y‖+‖unscaled a x‖≤_
    change ‖unscaled a x‖≤C*(x^2*L*Real.exp (-k*S)) at hxB
    linarith only [hxB,hyB']
  have hlocal : (h+1)*(2*Real.log (x+h))≤8*(x*L*U) := by
    calc
      _ ≤ (2*h)*(4*L) := mul_le_mul (by linarith) (by linarith only [hLg2]) (by positivity)
        (by positivity)
      _ = _ := by unfold h; ring
  refine hres.trans ?_
  have hd := (div_le_div_of_nonneg_right hsum hh.le).trans hdiv
  change _ ≤ (9*C+8)*(x*L*U)
  linarith only [hd,hlocal]

end GoldbachDot.HinzPerronUnsmoothRate

end

section
namespace GoldbachDot.HinzMitsuiPerronSlope
open Complex HinzWeightedDiskData HinzFiniteHolomorphicGrowth HinzPrincipalComplexSlope
  HinzGoldenSlope HinzMitsuiRealQuadraticStrip HinzMitsuiUnweightedSector

noncomputable def commonDiskScale (r s : ℝ) : ℝ :=
  max (1400*(1+2*Real.pi)) (4*(340+25*|idealDensity r s|))

noncomputable def modeSize (m t y : ℝ) : ℝ := m*(4+|t|)*(4+|y|)

theorem commonDiskScale_ge_one (r s : ℝ) : 1≤commonDiskScale r s := by
  unfold commonDiskScale
  exact (show (1:ℝ)≤1400*(1+2*Real.pi) by linarith [Real.pi_pos]).trans (le_max_left _ _)

theorem modeSize_ge_one {m t y : ℝ} (hm : 1≤m) : 1≤modeSize m t y := by
  unfold modeSize
  have htt : (1:ℝ)≤4+|t| := by linarith [abs_nonneg t]
  have hyy : (1:ℝ)≤4+|y| := by linarith [abs_nonneg y]
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hm htt) hyy

theorem majorant_modeSize {r s m t y u v : ℝ}
    (hm : 1≤m) (hu : |u|≤2*|t|) (hv : |v|≤2*|y|) :
    majorant (growth m u) v ≤ commonDiskScale r s * (modeSize m t y)^2 := by
  let p := 1+2*Real.pi
  let A := 4+|t|
  let B := 4+|y|
  have hp : 0<p := by unfold p; positivity
  have hA : 1≤A := by unfold A; linarith [abs_nonneg t]
  have hB : 1≤B := by unfold B; linarith [abs_nonneg y]
  have hg₁ : m^2+34*m≤35*m^2 := by nlinarith [mul_le_mul_of_nonneg_left hm (show 0≤m by linarith)]
  have hg₂ : 1+2*Real.pi*|u|≤2*p*A := by
    unfold p A
    have h := mul_le_mul_of_nonneg_left hu (show 0≤2*Real.pi by positivity)
    have hπ : 0≤Real.pi*|t| := by positivity
    linarith [Real.pi_pos]
  have hV : 4+|v|≤2*B := by unfold B; linarith
  have hG : growth m u≤(35*m^2)*(2*p*A) := by
    unfold growth
    exact mul_le_mul hg₁ hg₂ (by positivity) (by positivity)
  have hs : 1≤A*B := one_le_mul_of_one_le_of_one_le hA hB
  have hM : 0≤(35*m^2)*(2*p*A) := by
    have hA₀ : 0≤A := by linarith
    positivity
  calc
    _ ≤ 10*((35*m^2)*(2*p*A))*(2*B) := by
      unfold majorant
      exact mul_le_mul (mul_le_mul_of_nonneg_left hG (by norm_num)) hV (by positivity)
        (by positivity)
    _ = 1400*p*m^2*(A*B) := by ring
    _ ≤ 1400*p*m^2*(A*B)^2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left hs (show 0≤A*B by linarith)]
    _ = (1400*p)*(modeSize m t y)^2 := by unfold modeSize A B; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (le_max_left (1400*p) (4*(340+25*|idealDensity r s|))) (sq_nonneg (modeSize m t y))

theorem principal_modeSize {r s m t y v : ℝ} (hm : 1≤m) (hv : |v|≤2*|y|) :
    principalDiskBound r s v ≤ commonDiskScale r s*(modeSize m t y)^2 := by
  let A := 4+|t|
  let B := 4+|y|
  have hA : 1≤A := by unfold A; linarith [abs_nonneg t]
  have hB : 1≤B := by unfold B; linarith [abs_nonneg y]
  have hV : 4+|v|≤2*B := by unfold B; linarith
  have hM : B≤modeSize m t y := by
    have hh := one_le_mul_of_one_le_of_one_le hm hA
    exact le_mul_of_one_le_left (by linarith) hh
  calc
    _ ≤ (340+25*|idealDensity r s|)*(2*B)^2 := by
      unfold principalDiskBound
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hV _) (by positivity)
    _ = (4*(340+25*|idealDensity r s|))*B^2 := by ring
    _ ≤ _ := mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ (by linarith) hM _)
      (sq_nonneg _) (by positivity [commonDiskScale_ge_one r s])

noncomputable def commonLog (r s m t y : ℝ) : ℝ :=
  Real.log (commonDiskScale r s)+2*Real.log (modeSize m t y)+
    (∑' p : PS,(N p)^(-2:ℝ))+1

theorem commonLog_ge_one {r s m t y : ℝ} (hm : 1≤m) : 1≤commonLog r s m t y := by
  have h := Real.log_nonneg (commonDiskScale_ge_one r s)
  have hh := Real.log_nonneg (modeSize_ge_one (t:=t) (y:=y) hm)
  have hS : 0≤(∑' p : PS,(N p)^(-2:ℝ)) :=
    tsum_nonneg (fun p=>Real.rpow_nonneg (by linarith [N_ge_two p]) _)
  unfold commonLog
  linarith

theorem raw_log_of_disk_envelope {r s m t y A : ℝ} (hm : 1≤m) (hA : 0<A)
    (hB : A≤commonDiskScale r s*(modeSize m t y)^2) :
    Real.log A + (∑' p : PS,(N p)^(-2:ℝ))+1 ≤ commonLog r s m t y := by
  have h := Real.log_le_log hA hB
  have hp := zero_lt_one.trans_le (modeSize_ge_one (t:=t) (y:=y) hm)
  rw [Real.log_mul (zero_lt_one.trans_le (commonDiskScale_ge_one r s)).ne'
    (pow_pos hp 2).ne',Real.log_pow] at h
  unfold commonLog
  simpa using (add_le_add_right (add_le_add_right h (∑' p : PS,(N p)^(-2:ℝ))) (1:ℝ))

theorem error_log_envelope {r s m t y u v : ℝ} (hm : 1≤m) (hu : |u|≤2*|t|) (hv : |v|≤2*|y|) :
    error (growth m u) v≤HinzHorizontalZeroBound.diskConstant * commonLog r s m t y := by
  unfold error
  exact mul_le_mul_of_nonneg_left (raw_log_of_disk_envelope hm
    (zero_lt_one.trans_le (majorant_ge_one (growth_ge_one hm)))
    (majorant_modeSize hm hu hv)) HinzHorizontalZeroBound.diskConstant_pos.le

theorem principalError_log_envelope {r s m t y v : ℝ} (hm : 1≤m) (hv : |v|≤2*|y|) :
    principalError r s v≤HinzHorizontalZeroBound.diskConstant * commonLog r s m t y := by
  unfold principalError
  exact mul_le_mul_of_nonneg_left (raw_log_of_disk_envelope hm
    (zero_lt_one.trans_le (principalDiskBound_ge_one r s v))
    (principal_modeSize hm hv)) HinzHorizontalZeroBound.diskConstant_pos.le

 

theorem allModeError_log_envelope {r s C m t y : ℝ} (hC : 0≤C) (hm : 1≤m) :
    allModeError r s C m t y≤
      1+3*C+9*HinzHorizontalZeroBound.diskConstant*commonLog r s m t y := by
  let B := HinzHorizontalZeroBound.diskConstant*commonLog r s m t y
  have hB : 0≤B := mul_nonneg HinzHorizontalZeroBound.diskConstant_pos.le
    (zero_le_one.trans (commonLog_ge_one hm))
  have ht : |t|≤2*|t| := by linarith [abs_nonneg t]
  have hy : |y|≤2*|y| := by linarith [abs_nonneg y]
  have ht2 : |2*t|≤2*|t| := by simp [abs_mul]
  have hy2 : |2*y|≤2*|y| := by simp [abs_mul]
  have ht0 : |(0:ℝ)|≤2*|t| := by simp
  have hy0 : |(0:ℝ)|≤2*|y| := by simp
  unfold allModeError
  apply max_le
  · unfold finiteModeError
    have h1 : error (growth m t) y≤B := error_log_envelope hm ht hy
    have h2 : error (growth m (2*t)) (2*y)≤B := error_log_envelope hm ht2 hy2
    rw [show 9*HinzHorizontalZeroBound.diskConstant*commonLog r s m t y=9*B by unfold B; ring]
    linarith
  · unfold realModeError
    have h1 : error (growth m 0) 0≤B := error_log_envelope hm ht0 hy0
    have h2 : error (growth m 0) y≤B := error_log_envelope hm ht0 hy
    have h3 : principalError r s 0≤B := principalError_log_envelope hm hy0
    have h4 : principalError r s (2*y)≤B := principalError_log_envelope hm hy2
    rw [show 9*HinzHorizontalZeroBound.diskConstant*commonLog r s m t y=9*B by unfold B; ring]
    linarith

end GoldbachDot.HinzMitsuiPerronSlope

end

section
namespace GoldbachDot.HinzMitsuiPerronSlope
open Complex Real Filter Asymptotics
open HinzWeightedDiskData HinzFiniteHolomorphicGrowth HinzPrincipalComplexSlope
  HinzGoldenSlope HinzMitsuiRealQuadraticStrip HinzVaughan HinzMitsuiAngle HinzMitsuiShifted
  HinzMitsuiFiniteContinuation HinzAbelContinuation
open scoped Topology

set_option maxHeartbeats 1200000 in
noncomputable def polylogEnvelopeConstant (r s B : ℝ) : ℝ :=
  Real.log (commonDiskScale r s)+(∑' p : PS,(N p)^(-2:ℝ))+1+
    2*(Real.log 35+4*B+1)

set_option maxHeartbeats 1200000 in
theorem polylogEnvelopeConstant_pos (r s : ℝ) {B : ℝ} (hB : 0≤B) :
    0<polylogEnvelopeConstant r s B := by
  have h := Real.log_nonneg (commonDiskScale_ge_one r s)
  have h' : 0≤Real.log 35 := Real.log_nonneg (by norm_num)
  have hS : 0≤(∑' p : PS,(N p)^(-2:ℝ)) :=
    tsum_nonneg (fun p=>Real.rpow_nonneg (by linarith [N_ge_two p]) _)
  unfold polylogEnvelopeConstant
  linarith

 


set_option maxHeartbeats 1200000 in
theorem commonLog_polylog_cutoff {r s B L m t : ℝ}
    (hB : 0≤B) (hL : 1≤L) (hm : 1≤m) (hm' : m≤L^B) (ht : |t|≤L^B) :
    commonLog r s m t (Real.exp (Real.sqrt L)+2)≤
      polylogEnvelopeConstant r s B*Real.sqrt L := by
  let S := Real.sqrt L
  let T := Real.exp S
  have hS : 1≤S := Real.one_le_sqrt.mpr hL
  have hS0 : 0<S := by linarith
  have hT : 1≤T := Real.one_le_exp (by linarith)
  have hL0 : 0<L := by linarith
  have hLB : 1≤L^B := Real.one_le_rpow hL hB
  have ht' : 4+|t|≤5*L^B := by linarith
  have hT' : 4+|(T+2)|≤7*T := by rw [abs_of_nonneg (by linarith)]; linarith
  have hs : modeSize m t (T+2)≤35*L^(2*B)*T := by
    unfold modeSize
    have h := mul_le_mul (mul_le_mul hm' ht' (by positivity) (by positivity)) hT'
      (by positivity) (by positivity)
    have hh : (L^B*(5*L^B))*(7*T)=35*L^(2*B)*T := by
      rw [show 2*B=B+B by ring,Real.rpow_add hL0]
      ring
    exact h.trans_eq hh
  have hLog := Real.log_le_log (zero_lt_one.trans_le (modeSize_ge_one (t:=t) (y:=T+2) hm)) hs
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_mul (by norm_num : (35:ℝ)≠0)
    (Real.rpow_pos_of_pos hL0 _).ne',Real.log_rpow hL0,show Real.log T=S by exact Real.log_exp _] at hLog
  have hlogL : Real.log L≤2*S := by
    have h := Real.log_le_rpow_div hL0.le (by norm_num : (0:ℝ)<1/2)
    rw [←Real.sqrt_eq_rpow] at h
    nlinarith
  have hLog' : Real.log (modeSize m t (T+2)) ≤ (Real.log 35+4*B+1)*S := by
    have h := mul_le_mul_of_nonneg_left hlogL (by positivity : 0≤2*B)
    have h35 : 0≤Real.log 35 := Real.log_nonneg (by norm_num)
    have hh := le_mul_of_one_le_right h35 hS
    nlinarith only [hLog,h,hh]
  let A := Real.log (commonDiskScale r s)+(∑' p : PS,(N p)^(-2:ℝ))+1
  have hA : 0≤A := by
    unfold A
    have h := Real.log_nonneg (commonDiskScale_ge_one r s)
    have hS' : 0≤(∑' p : PS,(N p)^(-2:ℝ)) :=
      tsum_nonneg (fun p=>Real.rpow_nonneg (by linarith [N_ge_two p]) _)
    linarith
  unfold commonLog polylogEnvelopeConstant
  have hh := le_mul_of_one_le_right hA hS
  unfold A at hh
  change Real.log (commonDiskScale r s)+2*Real.log (modeSize m t (T+2))+
    (∑' p : PS,(N p)^(-2:ℝ))+1 ≤ _
  nlinarith only [hLog',hh]

 

set_option maxHeartbeats 1200000 in
theorem polylog_siegel_margin {B L m ε : ℝ} (hB : 0≤B) (hL : 1≤L) (hm : 1≤m)
    (hm' : m≤L^B) (hε : 0<ε) (hε' : B*ε≤1/2) :
    (Real.sqrt L)⁻¹≤m^(-ε) := by
  have hm0 : 0<m := zero_lt_one.trans_le hm
  have hL0 : 0<L := zero_lt_one.trans_le hL
  have hS : 0<Real.sqrt L := Real.sqrt_pos.mpr hL0
  have hp : m^ε≤Real.sqrt L := calc
    _ ≤ (L^B)^ε := Real.rpow_le_rpow hm0.le hm' hε.le
    _ = L^(B*ε) := (Real.rpow_mul hL0.le _ _).symm
    _ ≤ _ := by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hL hε'
  rw [Real.rpow_neg hm0.le]
  exact (inv_le_inv₀ hS (Real.rpow_pos_of_pos hm0 ε)).mpr hp

 


set_option maxHeartbeats 1200000 in
theorem actual_finite_perron_polylog {r s B : ℝ}
    (ht : r+s=1) (hn : r*s= -1) (hr : 1<r) (hB : 0≤B) :
    ∃ k K : ℝ, 0<k ∧ 0<K ∧
      ∀ (L : ℝ), 1≤L → ∀ (Q : Ideal GI) [Finite (GI⧸Q)], Q≠⊥ →
        (Nat.card (GI⧸Q):ℝ)≤L^B →
        ∀ (ψ : MulChar (GI⧸Q) ℂ), ψ≠1 →
        ∀ t : ℝ, |t|≤L^B → ψ (Ideal.Quotient.mk Q (periodUnit:GI))*wave t 1=1 →
        ∀ x y : ℝ, 1-k/Real.sqrt L≤x → x≤1+1/L → |y|≤Real.exp (Real.sqrt L) →
          ‖logDeriv (continued (twistedCoeff ht hn hr ψ t)) ((x:ℂ)+I*(y:ℂ))‖≤K*L := by
  obtain ⟨C,δ,hC,hδ,hSlope⟩ := actual_finite_perron_slope ht hn hr
  let ε := (2*(B+1))⁻¹
  have hε : 0<ε := by unfold ε; positivity
  have hε' : B*ε≤1/2 := by
    unfold ε
    rw [←div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity)).mpr
    ring_nf
    linarith
  obtain ⟨c,hc,hS⟩ := hSlope ε hε
  let P := polylogEnvelopeConstant r s B
  have hP : 0<P := polylogEnvelopeConstant_pos r s hB
  let A := 1+3*C+9*HinzHorizontalZeroBound.diskConstant*P
  have hA : 0<A := by unfold A; positivity [HinzHorizontalZeroBound.diskConstant_pos]
  let k := min (1/8:ℝ) (min (δ/(2*A)) (c/4))
  have hk : 0<k := lt_min (by norm_num) (lt_min (div_pos hδ (by positivity)) (by positivity))
  have hks : k≤1/8 := min_le_left _ _
  have hkδ : k≤δ/(2*A) := (min_le_right _ _).trans (min_le_left _ _)
  have hkc : k≤c/4 := (min_le_right _ _).trans (min_le_right _ _)
  let J := Real.log (14/13:ℝ)
  have hJ : 0<J := Real.log_pos (by norm_num)
  let K := (2000+(14+k⁻¹)/J)*P
  have hK : 0<K := by unfold K; positivity
  refine ⟨k,K,hk,hK,?_⟩
  intro L hL Q _ hQ hm' ψ hψ t ht₁ hCompat x y hx hx' hy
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
  have hExc : 2*η<c*m^(-ε) := by
    have hh := polylog_siegel_margin hB hL hm hm' hε hε'
    calc
      _ = (2*k)*S⁻¹ := by unfold η; ring
      _ < c*S⁻¹ := mul_lt_mul_of_pos_right (by linarith) (inv_pos.mpr hSp)
      _ ≤ _ := mul_le_mul_of_nonneg_left hh hc.le
  have hslope := hS Q hQ ψ hψ t hCompat T η hT hη hηs hWidth (Or.inr (Or.inr hExc))
    x y hx hx2 hy
  have hLg : Real.log (majorant (growth m t) T)+(∑' p : PS,(N p)^(-2:ℝ))+1≤P*S := by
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
  have hLp : 0≤Real.log (majorant (growth m t) T)+(∑' p : PS,(N p)^(-2:ℝ))+1 := by
    have h := Real.log_nonneg (majorant_ge_one (y:=T) (growth_ge_one (t:=t) hm))
    have hh : 0≤(∑' p : PS,(N p)^(-2:ℝ)) :=
      tsum_nonneg (fun p=>Real.rpow_nonneg (by linarith [N_ge_two p]) _)
    linarith
  refine hslope.trans ((mul_le_mul hSc hLg hLp
    (by have h := inv_nonneg.mpr hk.le; positivity)).trans_eq ?_)
  unfold K
  have hp : S*S=L := Real.mul_self_sqrt (zero_le_one.trans hL)
  nlinarith only [congrArg (fun z : ℝ=>((2000+(14+k⁻¹)/J)*P)*z) hp]

 
set_option maxHeartbeats 1200000 in
theorem polylog_stretched_exp_tends_zero (B : ℝ) {a : ℝ} (ha : 0<a) :
    Tendsto (fun X : ℝ=> (Real.log X)^B * Real.exp (-a*Real.sqrt (Real.log X))) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2*B) a ha).comp
    (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with X hX
  have hLX := Real.log_pos hX
  change (Real.sqrt (Real.log X))^(2*B)*Real.exp (-a*Real.sqrt (Real.log X)) = _
  rw [Real.rpow_mul (Real.sqrt_nonneg _),show ((Real.sqrt (Real.log X))^(2:ℝ))=Real.log X by
    rw [show (2:ℝ)=((2:ℕ):ℝ) by norm_num,Real.rpow_natCast,Real.sq_sqrt hLX.le]]

 

set_option maxHeartbeats 1200000 in
theorem polylog_stretched_exp_absorb (B C : ℝ) {a b : ℝ} (hab : b<a) :
    ∀ᶠ X : ℝ in atTop,
      C*(Real.log X)^B*Real.exp (-a*Real.sqrt (Real.log X)) ≤
        Real.exp (-b*Real.sqrt (Real.log X)) := by
  have h := (polylog_stretched_exp_tends_zero B (sub_pos.mpr hab)).const_mul C
  simp only [mul_zero] at h
  filter_upwards [h.eventually (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with X hX
  have hX' : C*((Real.log X)^B*Real.exp (-(a-b)*Real.sqrt (Real.log X)))<1 := hX
  have he : Real.exp (-a*Real.sqrt (Real.log X)) =
      Real.exp (-(a-b)*Real.sqrt (Real.log X))*Real.exp (-b*Real.sqrt (Real.log X)) := by
    rw [←Real.exp_add]
    congr 1
    ring
  rw [he]
  have hh := mul_le_mul_of_nonneg_right hX'.le (Real.exp_nonneg (-b*Real.sqrt (Real.log X)))
  convert hh using 1 <;> ring

end GoldbachDot.HinzMitsuiPerronSlope

end
