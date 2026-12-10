import Conjectures.Goldbach.GouRatiosPointwiseContinuation.Residual

open scoped Topology Classical
open Complex Set Filter
open GouMainAnalytic GouKernelBounds GouAffineContinuation GouRatiosInput
open Complex.HadamardThreeLines
namespace WideResidualBounds
noncomputable section

-- 复用已核验版本 a606aaa7 的竖带插值证明。中心覆盖至 91 log(2q)，
-- 边界剩余的 9 log(2q) 用于短移位，8 log(2q) 以外的尾项由高斯因子控制。
theorem tail_gaussian {q y:ℝ} (hq:3≤q) (hy:8*Real.log (2*q)≤|y|) :
    Real.exp (-y^2/2)≤q^(-11:ℝ) := by
  have hq0 : 0<q := by linarith
  have hx : 1≤Real.log q := by
    have hh : Real.exp 1≤q := Real.exp_one_lt_three.le.trans hq
    have hlog := Real.log_le_log (Real.exp_pos 1) hh
    simpa only [Real.log_exp] using hlog
  have hL : Real.log q≤Real.log (2*q) := Real.log_le_log hq0 (by linarith)
  have hy' : 8*Real.log q≤|y| := by linarith
  have hsq : 64*(Real.log q)^2≤y^2 := by nlinarith [sq_abs y]
  rw [Real.rpow_def_of_pos hq0]
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg (Real.log q-1)]

theorem left_bound (hGRH:GouRatioBounds.GRH) {ω η₀ Bexp:ℝ} (hB:0≤Bexp)
    (hin:∀ η:ℝ, 0<η → η<η₀ → ∀ ε:ℝ, 0<ε → ∃ C:ℝ, 0<C ∧
      ∀ (q:ℕ) [NeZero q], 1<q → ∀ a b s t:ℂ, box q η a b s t → ∃ V:ℂ,
        mainValue q a b s t V ∧ ‖GouParityRecovery.ratio q a b s t-V‖≤
        C*(q:ℝ)^(1-ω+ε)*(1+max (max |a.im| |b.im|) (max |s.im| |t.im|))^Bexp)
    {η ε:ℝ} (hη:0<η) (hη₀:η<η₀) (hε:0<ε) :
    ∃ C:ℝ, 0<C ∧ ∀ (q:ℕ) [NeZero q], 3≤q → ∀ A B c d:ℝ,
      |c|≤1 → |d|≤1 → 1≤|c+d| → ∀ s t:ℂ, s.re=1/2+η → t.re=1/2+η →
      |A|≤91*Real.log (2*(q:ℝ)) → |B|≤91*Real.log (2*(q:ℝ)) →
      |s.im|≤91*Real.log (2*(q:ℝ)) → |t.im|≤91*Real.log (2*(q:ℝ)) →
      ∀ y:ℝ, |y|<9*Real.log (2*(q:ℝ)) →
      ‖errorPath q A B c d s t ((y:ℂ)*Complex.I)‖≤
        C*(q:ℝ)^(-ω+ε)*(1+100*Real.log (2*(q:ℝ)))^Bexp := by
  obtain ⟨C,hC,hOff⟩ := off_pole_bound hB hin hη hη₀ hε
  refine ⟨C,hC,?_⟩
  intro q _ hq A B c d hc hd hcd s t hs ht hA hB' hS hT y hy
  have hq1 : 1<q := by omega
  have hlog : 0<Real.log (2*(q:ℝ)) := Real.log_pos (by exact_mod_cast (show 1<2*q by omega))
  have hcd0 : c+d≠0 := by intro he; rw [he,abs_zero] at hcd; linarith
  have hystrip (x:ℝ) : (x:ℂ)*Complex.I∈strip := by change |((x:ℂ)*Complex.I).re|<1/4; simp
  have hcont : ContinuousAt (fun x:ℝ=>‖errorPath q A B c d s t ((x:ℂ)*Complex.I)‖) y := by
    have hh := (errorPath_analytic hGRH q hq1 A B c d hc hd s t (by rw [hs]; linarith) (by rw [ht]; linarith)) _ (hystrip y)
    have hcmap : ContinuousAt (fun x:ℝ=>(x:ℂ)*Complex.I) y := by fun_prop
    exact (hh.continuousAt.comp (f:=fun x:ℝ=>(x:ℂ)*Complex.I) hcmap).norm
  apply GouBoundary.continuous_puncture_bound (p:=(pole A B c d).im) hcont hy
  intro x hx hxp
  have hzp : (x:ℂ)*Complex.I≠pole A B c d := by
    intro he
    have hh:=congrArg Complex.im he
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.I_im,Complex.ofReal_im,Complex.I_re,mul_one,mul_zero,add_zero] at hh
    exact hxp hh
  let a := GouAffineContinuation.arg A c ((x:ℂ)*Complex.I)
  let b := GouAffineContinuation.arg B d ((x:ℂ)*Complex.I)
  have ha : a.re=1/2 := by simp [a,arg_re]
  have hb : b.re=1/2 := by simp [b,arg_re]
  have hima : a.im=A+c*x := by simp [a,GouMainBound.arg_im]
  have himb : b.im=B+d*x := by simp [b,GouMainBound.arg_im]
  have hai : |a.im|≤100*Real.log (2*(q:ℝ)) := by
    rw [hima]
    have hh:=abs_add_le A (c*x)
    rw [abs_mul] at hh
    have hm:=mul_le_mul_of_nonneg_right hc (abs_nonneg x)
    linarith
  have hbi : |b.im|≤100*Real.log (2*(q:ℝ)) := by
    rw [himb]
    have hh:=abs_add_le B (d*x)
    rw [abs_mul] at hh
    have hm:=mul_le_mul_of_nonneg_right hd (abs_nonneg x)
    linarith
  have hbox : box q η a b s t := by
    refine ⟨ha,hb,hs,ht,?_⟩
    exact max_le (max_le hai hbi) (max_le (by linarith) (by linarith))
  have hab : a+b≠1 := by
    intro he
    have hh:=arg_sum_identity A B c d hcd0 ((x:ℂ)*Complex.I)
    change a+b-1=_ at hh
    rw [he,sub_self] at hh
    have hmul:=mul_eq_zero.mp hh.symm
    rcases hmul with h | h
    · exact hcd0 (by exact_mod_cast h)
    · exact hzp (sub_eq_zero.mp h)
  have hh:=hOff q hq1 a b s t hbox hab
  unfold errorPath
  rw [path_main_eq q A B c d hc hd hcd0 s t (hystrip x) hzp,norm_div,Complex.norm_natCast]
  exact hh

theorem coarse_log_bound (hGRH:GouRatioBounds.GRH) {η ε:ℝ} (hη:0<η) (hη4:η≤1/4) (hε:0<ε) :
    ∃ K:ℝ, 0<K ∧ ∀ (q:ℕ) [NeZero q], 3≤q → ∀ A B c d:ℝ,
      |c|≤1 → |d|≤1 → 1≤|c+d| → ∀ s t:ℂ, s.re=1/2+η → t.re=1/2+η →
      |A|≤91*Real.log (2*(q:ℝ)) → |B|≤91*Real.log (2*(q:ℝ)) →
      |s.im|≤91*Real.log (2*(q:ℝ)) → |t.im|≤91*Real.log (2*(q:ℝ)) →
      ∀ z:ℂ, z∈strip → ‖errorPath q A B c d s t z‖≤
        K*(q:ℝ)^(10+ε)*(1+|z.im|)^10 := by
  obtain ⟨K,hK,hE⟩ := GouErrorCrude.error_bound hGRH η hη hη4
  obtain ⟨C,hC,hL⟩ := GouGaussianBounds.logarithmic_power_bound 10 ε (by norm_num) hε
  refine ⟨K*800^10*C,by positivity,?_⟩
  intro q _ hq A B c d hc hd hcd s t hs ht hA hB hS hT z hz
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (show 1≤q by omega)
  have hq0 : (0:ℝ)<q := by linarith
  have hlog : 0≤Real.log (2*(q:ℝ)) := Real.log_nonneg (by linarith)
  have hh : height (GouAffineContinuation.arg A c z) (GouAffineContinuation.arg B d z) s t≤
      800*(1+Real.log (2*(q:ℝ)))*(1+|z.im|) := by
    apply (GouErrorCrude.affine_height_bound A B c d hc hd s t z).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith
  have hl := hL (q:ℝ) hq1
  rw [show (10:ℝ)=(10:ℕ) by norm_num,Real.rpow_natCast] at hl
  apply (hE q hq A B c d hc hd hcd s t hs ht z hz).trans
  calc
    _ ≤ K*(q:ℝ)^10*(800*(1+Real.log (2*(q:ℝ)))*(1+|z.im|))^10 := by
      gcongr
      exact (GouMainBound.height_pos _ _ _ _).trans' (by norm_num)
    _ = K*800^10*(q:ℝ)^10*(1+Real.log (2*(q:ℝ)))^10*(1+|z.im|)^10 := by ring
    _ ≤ K*800^10*(q:ℝ)^10*(C*(q:ℝ)^ε)*(1+|z.im|)^10 := by gcongr
    _ = _ := by
      rw [Real.rpow_add hq0,show (10:ℝ)=(10:ℕ) by norm_num,Real.rpow_natCast]
      ring

theorem damp_left_tail {F:ℂ→ℂ} {K q ε ω:ℝ} (hK:0<K) (hq:3≤q) (hω:ω≤1/2)
    (hF:∀ z:ℂ, z.re=0 → ‖F z‖≤K*q^(10+ε)*(1+|z.im|)^10) :
    ∀ z:ℂ, z.re=0 → 8*Real.log (2*q)≤|z.im| →
      ‖GouInterpolation.damp F z‖≤K*Real.exp 50*q^(-ω+ε) := by
  intro z hz hy
  have hq0 : 0<q := by linarith
  rw [GouInterpolation.damp,norm_mul,Complex.norm_exp]
  have hre : (z^2).re= -z.im^2 := by simp [pow_two,Complex.mul_re,hz]
  rw [hre]
  have hg:=GouGaussianBounds.polynomial_gaussian_half 10 z.im (by norm_num)
  norm_num only [show (10:ℝ)=(10:ℕ) by norm_num,Real.rpow_natCast] at hg
  have ht:=WideResidualBounds.tail_gaussian hq hy
  calc
    _ ≤ Real.exp (-z.im^2)*(K*q^(10+ε)*(1+|z.im|)^10) := mul_le_mul_of_nonneg_left (hF z hz) (Real.exp_pos _).le
    _ = K*q^(10+ε)*((1+|z.im|)^10*Real.exp (-z.im^2/2))*Real.exp (-z.im^2/2) := by
      have he : Real.exp (-z.im^2)=Real.exp (-z.im^2/2)*Real.exp (-z.im^2/2) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [he]
      ring
    _ ≤ K*q^(10+ε)*Real.exp 50*q^(-11:ℝ) := by gcongr; rw [← Real.rpow_natCast (1+|z.im|) 10]; exact hg
    _ = K*Real.exp 50*q^(-1+ε) := by
      calc
        _ = K*Real.exp 50*(q^(10+ε)*q^(-11:ℝ)) := by ring
        _ = _ := by rw [← Real.rpow_add hq0]; congr 2 <;> ring
    _ ≤ _ := by gcongr <;> linarith

theorem continued_error (hGRH:GouRatioBounds.GRH) {ω η₀ Bexp:ℝ} (hω:ω≤1/2) (hB:0≤Bexp)
    (hin:∀ η:ℝ, 0<η → η<η₀ → ∀ ε:ℝ, 0<ε → ∃ C:ℝ, 0<C ∧
      ∀ (q:ℕ) [NeZero q], 1<q → ∀ a b s t:ℂ, box q η a b s t → ∃ V:ℂ,
        mainValue q a b s t V ∧ ‖GouParityRecovery.ratio q a b s t-V‖≤
        C*(q:ℝ)^(1-ω+ε)*(1+max (max |a.im| |b.im|) (max |s.im| |t.im|))^Bexp)
    {η ε:ℝ} (hη:0<η) (hη₀:η<η₀) (hη4:η≤1/4) (hε:0<ε) :
    ∃ C:ℝ, 0<C ∧ ∀ (q:ℕ) [NeZero q], 3≤q → ∀ A B c d:ℝ,
      |c|≤1 → |d|≤1 → 1≤|c+d| → ∀ s t:ℂ, s.re=1/2+η → t.re=1/2+η →
      |A|≤91*Real.log (2*(q:ℝ)) → |B|≤91*Real.log (2*(q:ℝ)) →
      |s.im|≤91*Real.log (2*(q:ℝ)) → |t.im|≤91*Real.log (2*(q:ℝ)) →
      ∀ δ:ℝ, 0≤δ → δ≤1/8 → ‖errorPath q A B c d s t (δ:ℂ)‖≤
        C*(q:ℝ)^(-ω+8*δ*(10+ω)+ε) := by
  obtain ⟨CL,hCL,hLeft⟩ := WideResidualBounds.left_bound hGRH hB hin hη hη₀ (by linarith : 0<ε/2)
  obtain ⟨CP,hCP,hLog⟩ := GouGaussianBounds.logarithmic_power_bound Bexp (ε/2) hB (by linarith)
  obtain ⟨CK,hCK,hCoarse⟩ := WideResidualBounds.coarse_log_bound hGRH hη hη4 hε
  let CN : ℝ := CL*100^Bexp*CP
  let CT : ℝ := CK*Real.exp 50
  let CR : ℝ := CK*Real.exp (1/64)*Real.exp 25
  let C : ℝ := CN+CT+CR
  have hCN : 0<CN := by dsimp [CN]; positivity
  have hCT : 0<CT := by dsimp [CT]; positivity
  have hCR : 0<CR := by dsimp [CR]; positivity
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro q _ hq A B c d hc hd hcd s t hs ht hA hB' hS hT δ hδ0 hδ1
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (show 1≤q by omega)
  have hq3 : (3:ℝ)≤q := by exact_mod_cast hq
  have hq0 : (0:ℝ)<q := by linarith
  have hL : 0<Real.log (2*(q:ℝ)) := Real.log_pos (by linarith)
  let F := errorPath q A B c d s t
  have hf (z:ℂ) (hz:z∈strip) : ‖F z‖≤CK*(q:ℝ)^(10+ε)*(1+|z.im|)^10 :=
    hCoarse q hq A B c d hc hd hcd s t hs ht hA hB' hS hT z hz
  have hfl (z:ℂ) (hz:z.re=0) := hf z (by change |z.re|<1/4; rw [hz]; norm_num)
  have hfr (z:ℂ) (hz:z.re=1/8) := hf z (by change |z.re|<1/4; rw [hz]; norm_num)
  have hright : ∀ z:ℂ, z.re=1/8 → ‖GouInterpolation.damp F z‖≤C*(q:ℝ)^(10+ε) := by
    intro z hz
    apply (GouGaussianCoarse.damp_right hCK hq0 hfr z hz).trans
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hq0.le _)
    change CR≤C
    dsimp [C]
    linarith
  have hleft : ∀ z:ℂ, z.re=0 → ‖GouInterpolation.damp F z‖≤C*(q:ℝ)^(-ω+ε) := by
    intro z hz
    by_cases hy : |z.im|<8*Real.log (2*(q:ℝ))
    · have hzid : (z.im:ℂ)*Complex.I=z := by apply Complex.ext <;> simp [hz]
      have hb:=hLeft q hq A B c d hc hd hcd s t hs ht hA hB' hS hT z.im (by linarith)
      rw [hzid] at hb
      have hpoly : (1+100*Real.log (2*(q:ℝ)))^Bexp≤100^Bexp*CP*(q:ℝ)^(ε/2) := by
        calc
          _ ≤ (100*(1+Real.log (2*(q:ℝ))))^Bexp := Real.rpow_le_rpow (by positivity) (by linarith) hB
          _ = 100^Bexp*(1+Real.log (2*(q:ℝ)))^Bexp := Real.mul_rpow (by norm_num) (by positivity)
          _ ≤ 100^Bexp*(CP*(q:ℝ)^(ε/2)) := mul_le_mul_of_nonneg_left (hLog (q:ℝ) hq1) (by positivity)
          _ = _ := by ring
      have hnorm : ‖GouInterpolation.damp F z‖≤‖F z‖ := by
        rw [GouInterpolation.damp,norm_mul,Complex.norm_exp]
        have hre : (z^2).re= -z.im^2 := by simp [pow_two,Complex.mul_re,hz]
        rw [hre]
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg z.im]))
      apply hnorm.trans
      apply hb.trans
      calc
        _ ≤ CL*(q:ℝ)^(-ω+ε/2)*(100^Bexp*CP*(q:ℝ)^(ε/2)) := mul_le_mul_of_nonneg_left hpoly (by positivity)
        _ = CN*(q:ℝ)^(-ω+ε) := by
          dsimp [CN]
          calc
            _ = (CL*100^Bexp*CP)*((q:ℝ)^(-ω+ε/2)*(q:ℝ)^(ε/2)) := by ring
            _ = _ := by rw [← Real.rpow_add hq0]; congr 2 <;> ring
        _ ≤ _ := by apply mul_le_mul_of_nonneg_right _ (by positivity); dsimp [C]; linarith
    · apply (WideResidualBounds.damp_left_tail hCK hq3 hω hfl z hz (le_of_not_gt hy)).trans
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      change CT≤C
      dsimp [C]
      linarith
  have hbound : BddAbove ((norm ∘ GouInterpolation.damp F) '' verticalClosedStrip 0 (1/8)) := by
    apply GouInterpolation.damp_bounded (A:=CK*(q:ℝ)^(10+ε)) (D:=10) (by positivity) (by norm_num)
    intro z hz
    have hh:=hf z (GouContinuedError.closedStrip_subset hz)
    rw [← Real.rpow_natCast (1+|z.im|) 10] at hh
    exact hh
  have han := errorPath_analytic hGRH q (by omega) A B c d hc hd s t (by rw [hs]; linarith) (by rw [ht]; linarith)
  exact GouInterpolation.power_interpolation_general hq0 hC hδ0 hδ1 (GouContinuedError.damp_diffCont han) hbound hleft hright

theorem continued_pair (hGRH:GouRatioBounds.GRH) {ω η₀ Bexp:ℝ} (hω:ω≤1/2) (hB:0≤Bexp)
    (hin:∀ η:ℝ, 0<η → η<η₀ → ∀ ε:ℝ, 0<ε → ∃ C:ℝ, 0<C ∧
      ∀ (q:ℕ) [NeZero q], 1<q → ∀ a b s t:ℂ, box q η a b s t → ∃ V:ℂ,
        mainValue q a b s t V ∧ ‖GouParityRecovery.ratio q a b s t-V‖≤
        C*(q:ℝ)^(1-ω+ε)*(1+max (max |a.im| |b.im|) (max |s.im| |t.im|))^Bexp)
    {η ε:ℝ} (hη:0<η) (hη₀:η<η₀) (hη4:η≤1/4) (hε:0<ε) :
    ∃ C:ℝ, 0<C ∧ ∀ (q:ℕ) [NeZero q], 3≤q → ∀ δ:ℝ, 0<δ → δ≤1/8 →
      ∀ a b s t:ℂ, |a.re-1/2|≤δ → |b.re-1/2|≤δ → δ≤|a.re+b.re-1| →
      s.re=1/2+η → t.re=1/2+η →
      |a.im|≤91*Real.log (2*(q:ℝ)) → |b.im|≤91*Real.log (2*(q:ℝ)) →
      |s.im|≤91*Real.log (2*(q:ℝ)) → |t.im|≤91*Real.log (2*(q:ℝ)) →
      ‖GouParityRecovery.ratio q a b s t-rawRegularized q a b s t‖≤
        C*(q:ℝ)^(1-ω+8*δ*(10+ω)+ε) := by
  obtain ⟨C,hC,hE⟩ := WideResidualBounds.continued_error hGRH hω hB hin hη hη₀ hη4 hε
  refine ⟨C,hC,?_⟩
  intro q _ hq δ hδ hδ1 a b s t ha hb hab hs ht hA hB' hS hT
  let c := (a.re-1/2)/δ
  let d := (b.re-1/2)/δ
  have hc : |c|≤1 := by rw [show c=(a.re-1/2)/δ from rfl,abs_div,abs_of_pos hδ]; exact (div_le_one hδ).mpr ha
  have hd : |d|≤1 := by rw [show d=(b.re-1/2)/δ from rfl,abs_div,abs_of_pos hδ]; exact (div_le_one hδ).mpr hb
  have hcd : 1≤|c+d| := by
    have he : c+d=(a.re+b.re-1)/δ := by dsimp [c,d]; ring
    rw [he,abs_div,abs_of_pos hδ]
    exact (one_le_div hδ).mpr hab
  have hcd0 : c+d≠0 := by intro he; rw [he,abs_zero] at hcd; linarith
  have hz : (δ:ℂ)∈strip := by change |(δ:ℂ).re|<1/4; rw [Complex.ofReal_re,abs_of_pos hδ]; linarith
  have hzp : (δ:ℂ)≠pole a.im b.im c d := by
    intro he
    have hh:=congrArg Complex.re he
    rw [Complex.ofReal_re,pole_re] at hh
    linarith
  have he:=hE q hq a.im b.im c d hc hd hcd s t hs ht hA hB' hS hT δ hδ.le hδ1
  unfold errorPath at he
  rw [path_main_eq q a.im b.im c d hc hd hcd0 s t hz hzp] at he
  change ‖(GouParityRecovery.ratio q (GouAffineContinuation.arg a.im ((a.re-1/2)/δ) δ)
      (GouAffineContinuation.arg b.im ((b.re-1/2)/δ) δ) s t-
    rawRegularized q (GouAffineContinuation.arg a.im ((a.re-1/2)/δ) δ)
      (GouAffineContinuation.arg b.im ((b.re-1/2)/δ) δ) s t)/(q:ℂ)‖≤_ at he
  rw [GouContinuedPair.represent a δ hδ.ne',GouContinuedPair.represent b δ hδ.ne',norm_div,Complex.norm_natCast] at he
  have hq0 : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have hh:=(div_le_iff₀ hq0).mp he
  apply hh.trans_eq
  calc
    _ = C*((q:ℝ)^(-ω+8*δ*(10+ω)+ε)*(q:ℝ)^(1:ℝ)) := by rw [Real.rpow_one]; ring
    _ = _ := by rw [← Real.rpow_add hq0]; congr 2 <;> ring

end
end WideResidualBounds
