import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.ContinuedError
open scoped Topology Classical
open Complex Set
open GouMainAnalytic GouAffineContinuation GouRatiosInput
namespace GouContinuedPair
noncomputable section

theorem represent (a:ℂ) (δ:ℝ) (hδ:δ≠0) :
    GouAffineContinuation.arg a.im ((a.re-1/2)/δ) (δ:ℂ)=a := by
  apply Complex.ext
  · rw [arg_re,Complex.ofReal_re]
    field_simp
    <;> ring
  · simp [GouMainBound.arg_im]

theorem continued_pair (hGRH:GouRatioBounds.GRH) {ω η₀ Bexp:ℝ} (hω:ω≤1/2) (hB:0≤Bexp)
    (hin:∀ η:ℝ, 0<η → η<η₀ → ∀ ε:ℝ, 0<ε → ∃ C:ℝ, 0<C ∧
      ∀ (q:ℕ) [NeZero q], 1<q → ∀ a b s t:ℂ, box q η a b s t → ∃ V:ℂ,
        mainValue q a b s t V ∧ ‖GouParityRecovery.ratio q a b s t-V‖≤
        C*(q:ℝ)^(1-ω+ε)*(1+max (max |a.im| |b.im|) (max |s.im| |t.im|))^Bexp)
    {η ε:ℝ} (hη:0<η) (hη₀:η<η₀) (hη4:η≤1/4) (hε:0<ε) :
    ∃ C:ℝ, 0<C ∧ ∀ (q:ℕ) [NeZero q], 3≤q → ∀ δ:ℝ, 0<δ → δ≤1/8 →
      ∀ a b s t:ℂ, |a.re-1/2|≤δ → |b.re-1/2|≤δ → δ≤|a.re+b.re-1| →
      s.re=1/2+η → t.re=1/2+η →
      |a.im|≤10*Real.log (2*(q:ℝ)) → |b.im|≤10*Real.log (2*(q:ℝ)) →
      |s.im|≤10*Real.log (2*(q:ℝ)) → |t.im|≤10*Real.log (2*(q:ℝ)) →
      ‖GouParityRecovery.ratio q a b s t-rawRegularized q a b s t‖≤
        C*(q:ℝ)^(1-ω+8*δ*(10+ω)+ε) := by
  obtain ⟨C,hC,hE⟩ := GouContinuedError.continued_error hGRH hω hB hin hη hη₀ hη4 hε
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
  rw [represent a δ hδ.ne',represent b δ hδ.ne',norm_div,Complex.norm_natCast] at he
  have hq0 : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have hh:=(div_le_iff₀ hq0).mp he
  apply hh.trans_eq
  calc
    _ = C*((q:ℝ)^(-ω+8*δ*(10+ω)+ε)*(q:ℝ)^(1:ℝ)) := by rw [Real.rpow_one]; ring
    _ = _ := by rw [← Real.rpow_add hq0]; congr 2 <;> ring

end
end GouContinuedPair
