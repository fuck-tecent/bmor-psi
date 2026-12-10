import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.GaussianCoarse
open scoped Topology Classical
open Complex Set Filter
open GouMainAnalytic GouKernelBounds GouAffineContinuation GouRatiosInput
open Complex.HadamardThreeLines
namespace GouContinuedError
noncomputable section

theorem closedStrip_subset : verticalClosedStrip 0 (1/8) ⊆ strip := by
  intro z hz
  change |z.re|<1/4
  rw [abs_of_nonneg hz.1]
  linarith [hz.2]

theorem damp_diffCont {F:ℂ→ℂ} (hF:AnalyticOnNhd ℂ F strip) :
    DiffContOnCl ℂ (GouInterpolation.damp F) (verticalStrip 0 (1/8)) := by
  have hcl : closure (verticalStrip 0 (1/8)) ⊆ verticalClosedStrip 0 (1/8) := by
    apply closure_minimal
    · intro z hz
      exact ⟨hz.1.le,hz.2.le⟩
    · exact isClosed_Icc.preimage Complex.continuous_re
  apply DifferentiableOn.diffContOnCl
  intro z hz
  have hh:=hF z (closedStrip_subset (hcl hz))
  exact ((by fun_prop : DifferentiableAt ℂ (fun w:ℂ=>Complex.exp (w^2)) z).mul hh.differentiableAt).differentiableWithinAt

theorem continued_error (hGRH:GouRatioBounds.GRH) {ω η₀ Bexp:ℝ} (hω:ω≤1/2) (hB:0≤Bexp)
    (hin:∀ η:ℝ, 0<η → η<η₀ → ∀ ε:ℝ, 0<ε → ∃ C:ℝ, 0<C ∧
      ∀ (q:ℕ) [NeZero q], 1<q → ∀ a b s t:ℂ, box q η a b s t → ∃ V:ℂ,
        mainValue q a b s t V ∧ ‖GouParityRecovery.ratio q a b s t-V‖≤
        C*(q:ℝ)^(1-ω+ε)*(1+max (max |a.im| |b.im|) (max |s.im| |t.im|))^Bexp)
    {η ε:ℝ} (hη:0<η) (hη₀:η<η₀) (hη4:η≤1/4) (hε:0<ε) :
    ∃ C:ℝ, 0<C ∧ ∀ (q:ℕ) [NeZero q], 3≤q → ∀ A B c d:ℝ,
      |c|≤1 → |d|≤1 → 1≤|c+d| → ∀ s t:ℂ, s.re=1/2+η → t.re=1/2+η →
      |A|≤10*Real.log (2*(q:ℝ)) → |B|≤10*Real.log (2*(q:ℝ)) →
      |s.im|≤10*Real.log (2*(q:ℝ)) → |t.im|≤10*Real.log (2*(q:ℝ)) →
      ∀ δ:ℝ, 0≤δ → δ≤1/8 → ‖errorPath q A B c d s t (δ:ℂ)‖≤
        C*(q:ℝ)^(-ω+8*δ*(10+ω)+ε) := by
  obtain ⟨CL,hCL,hLeft⟩ := GouBoundary.left_bound hGRH hB hin hη hη₀ (by linarith : 0<ε/2)
  obtain ⟨CP,hCP,hLog⟩ := GouGaussianBounds.logarithmic_power_bound Bexp (ε/2) hB (by linarith)
  obtain ⟨CK,hCK,hCoarse⟩ := GouGaussianCoarse.coarse_log_bound hGRH hη hη4 hε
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
    by_cases hy : |z.im|<80*Real.log (2*(q:ℝ))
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
    · apply (GouGaussianCoarse.damp_left_tail hCK hq3 hω hfl z hz (le_of_not_gt hy)).trans
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      change CT≤C
      dsimp [C]
      linarith
  have hbound : BddAbove ((norm ∘ GouInterpolation.damp F) '' verticalClosedStrip 0 (1/8)) := by
    apply GouInterpolation.damp_bounded (A:=CK*(q:ℝ)^(10+ε)) (D:=10) (by positivity) (by norm_num)
    intro z hz
    have hh:=hf z (closedStrip_subset hz)
    rw [← Real.rpow_natCast (1+|z.im|) 10] at hh
    exact hh
  have han := errorPath_analytic hGRH q (by omega) A B c d hc hd s t (by rw [hs]; linarith) (by rw [ht]; linarith)
  exact GouInterpolation.power_interpolation_general hq0 hC hδ0 hδ1 (damp_diffCont han) hbound hleft hright

end
end GouContinuedError
