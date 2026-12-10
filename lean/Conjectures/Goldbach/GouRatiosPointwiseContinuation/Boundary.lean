import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.ErrorCrude
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.RatiosInput
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.GaussianBounds
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.Interpolation
open scoped Topology Classical
open Complex Set Filter
open GouMainAnalytic GouKernelBounds GouAffineContinuation GouRatiosInput
namespace GouBoundary
noncomputable section

theorem continuous_puncture_bound {g:ℝ→ℝ} {T y p C:ℝ} (hg:ContinuousAt g y)
    (hy:|y|<T) (h:∀ x:ℝ, |x|<T → x≠p → g x≤C) : g y≤C := by
  by_cases hyp : y=p
  · subst p
    have ht : Tendsto g (𝓝[>] y) (𝓝 (g y)) := hg.tendsto.mono_left nhdsWithin_le_nhds
    apply le_of_tendsto ht
    have he : ∀ᶠ x:ℝ in 𝓝 y, |x|<T := (isOpen_lt continuous_abs continuous_const).mem_nhds hy
    filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with x hx hxy
    exact h x hx (ne_of_gt hxy)
  · exact h y hy hyp

def baseHeight (A B:ℝ) (s t:ℂ) : ℝ := 1+|A|+|B|+|s.im|+|t.im|

theorem left_bound (hGRH:GouRatioBounds.GRH) {ω η₀ Bexp:ℝ} (hB:0≤Bexp)
    (hin:∀ η:ℝ, 0<η → η<η₀ → ∀ ε:ℝ, 0<ε → ∃ C:ℝ, 0<C ∧
      ∀ (q:ℕ) [NeZero q], 1<q → ∀ a b s t:ℂ, box q η a b s t → ∃ V:ℂ,
        mainValue q a b s t V ∧ ‖GouParityRecovery.ratio q a b s t-V‖≤
        C*(q:ℝ)^(1-ω+ε)*(1+max (max |a.im| |b.im|) (max |s.im| |t.im|))^Bexp)
    {η ε:ℝ} (hη:0<η) (hη₀:η<η₀) (hε:0<ε) :
    ∃ C:ℝ, 0<C ∧ ∀ (q:ℕ) [NeZero q], 3≤q → ∀ A B c d:ℝ,
      |c|≤1 → |d|≤1 → 1≤|c+d| → ∀ s t:ℂ, s.re=1/2+η → t.re=1/2+η →
      |A|≤10*Real.log (2*(q:ℝ)) → |B|≤10*Real.log (2*(q:ℝ)) →
      |s.im|≤10*Real.log (2*(q:ℝ)) → |t.im|≤10*Real.log (2*(q:ℝ)) →
      ∀ y:ℝ, |y|<90*Real.log (2*(q:ℝ)) →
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
  apply continuous_puncture_bound (p:=(pole A B c d).im) hcont hy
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

end
end GouBoundary
