import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.FreeCutoffScale
import Mathlib.Tactic.Ring

open Filter
namespace SignedArcs

theorem eventually_page_constraints :
    ∀ᶠ X : ℝ in atTop, 2≤X ∧ Real.exp 16≤Real.sqrt X ∧
      ∀ K : ℝ, K≤Real.exp ((Real.log X)^(1/5:ℝ)) →
        K+2≤Real.exp (Real.sqrt (Real.log (Real.sqrt X))) := by
  have hlog₁ := (Real.tendsto_log_atTop.eventually_ge_atTop 32)
  have hlog₂ := ((tendsto_rpow_atTop (show 0<(1/5:ℝ) by norm_num)).comp
    Real.tendsto_log_atTop).eventually_ge_atTop (Real.log 3)
  have hlog₃ := ((tendsto_rpow_atTop (show 0<(3/10:ℝ) by norm_num)).comp
    Real.tendsto_log_atTop).eventually_ge_atTop 4
  filter_upwards [eventually_ge_atTop (2:ℝ), hlog₁, hlog₂, hlog₃] with X hX h1 h2 h3
  have hX0 : 0<X := by linarith
  let L := Real.log X
  change 32≤L at h1
  change Real.log 3≤L^(1/5:ℝ) at h2
  change 4≤L^(3/10:ℝ) at h3
  have hLp : 0<L := by linarith
  have hs : 0<Real.sqrt X := Real.sqrt_pos.mpr hX0
  have hls : Real.log (Real.sqrt X)=L/2 := by
    rw [Real.sqrt_eq_rpow,Real.log_rpow hX0]
    unfold L
    ring
  refine ⟨hX,(Real.le_log_iff_exp_le hs).1 (by rw [hls]; linarith),?_⟩
  intro K hK
  have hE1 : 1≤Real.exp (L^(1/5:ℝ)) := Real.one_le_exp (by positivity)
  have h5 : 2*L^(1/5:ℝ)≤Real.sqrt (L/2) := by
    have hm := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hLp.le (1/5:ℝ))
    have heq : L^(3/10:ℝ)*L^(1/5:ℝ)=Real.sqrt L := by
      rw [← Real.rpow_add hLp,Real.sqrt_eq_rpow]
      norm_num
    rw [heq] at hm
    have hDiv : Real.sqrt (L/2) = Real.sqrt L / Real.sqrt 2 := Real.sqrt_div hLp.le _
    rw [hDiv]
    have hsq : Real.sqrt 2≤2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    apply (le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2))).2
    have hc := mul_le_mul_of_nonneg_left hsq (show 0≤2*L^(1/5:ℝ) by positivity)
    linarith only [hc,hm]
  calc
    K+2 ≤ 3*Real.exp (L^(1/5:ℝ)) := by linarith only [hK,hE1]
    _ = Real.exp (Real.log 3 + L^(1/5:ℝ)) := by rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<3)]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      rw [hls]
      linarith only [h2,h5]

end SignedArcs
