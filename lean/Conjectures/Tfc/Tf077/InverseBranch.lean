import Conjectures.Tfc.Route251.Part4Band
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

open Filter TfcRoute251
open scoped Topology

namespace Tf77
noncomputable section

/-- The analytic solution of an equation whose field derivative is invertible,
with local existence and uniqueness of the solution. -/
theorem analytic_branch_exists {F : ℝ × Field → Field} {z : Field}
    (ha : AnalyticAt ℝ F (4,z)) (h0 : F (4,z) = 0)
    (hd : Function.Bijective (fderiv ℝ (fun w => F (4,w)) z)) :
    ∃ f : ℝ → Field, AnalyticAt ℝ f 4 ∧ f 4 = z ∧
      (∀ᶠ q : ℝ in 𝓝 4, F (q, f q) = 0) ∧
      (∀ᶠ p : ℝ × Field in 𝓝 (4,z), F p = 0 → p.2 = f p.1) := by
  let G : ℝ × Field → ℝ × Field := fun p => (p.1, F p)
  let D := fderiv ℝ F (4,z)
  let T := (ContinuousLinearMap.fst ℝ ℝ Field).prod D
  have hD : Function.Bijective (fun w : Field => D (0,w)) := by
    have hder : HasFDerivAt (fun w : Field => F (4,w))
        (D.comp (ContinuousLinearMap.inr ℝ ℝ Field)) z :=
      ha.differentiableAt.hasFDerivAt.comp z (hasFDerivAt_prodMk_right (𝕜 := ℝ) (4 : ℝ) z)
    rw [hder.fderiv] at hd
    exact hd
  have hT : Function.Bijective T := by
    constructor
    · intro x y he
      change (x.1, D x) = (y.1, D y) at he
      have h₁ := congrArg (@Prod.fst ℝ Field) he
      have h₂ := congrArg (@Prod.snd ℝ Field) he
      change x.1 = y.1 at h₁
      change D x = D y at h₂
      have hx : x = (x.1, (0 : Field)) + (0, x.2) := by simp
      have hy : y = (x.1, (0 : Field)) + (0, y.2) := by simp [h₁]
      rw [hx, hy, map_add, map_add, add_right_inj] at h₂
      exact Prod.ext h₁ (hD.1 h₂)
    · intro y
      obtain ⟨w, hw⟩ := hD.2 (y.2 - D (y.1, 0))
      refine ⟨(y.1,w), Prod.ext rfl ?_⟩
      change D (0,w) = y.2 - D (y.1,0) at hw
      change D (y.1,w) = y.2
      rw [show (y.1,w) = (y.1, (0 : Field)) + (0,w) by simp, map_add, hw, add_sub_cancel]
  let e := ContinuousLinearEquiv.ofBijective T
    (LinearMap.ker_eq_bot.mpr hT.1) (LinearMap.range_eq_top.mpr hT.2)
  have hG : AnalyticAt ℝ G (4,z) := (analyticAt_fst (𝕜 := ℝ)).prod ha
  have hGT : HasStrictFDerivAt G (e : (ℝ × Field) →L[ℝ] (ℝ × Field)) (4,z) := by
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact hasStrictFDerivAt_fst.prodMk ha.hasStrictFDerivAt
  let P := hGT.toOpenPartialHomeomorph G
  have hs : (4,z) ∈ P.source := hGT.mem_toOpenPartialHomeomorph_source
  have he0 : P (4,z) = (4,0) := by change (4,F (4,z)) = (4,0); rw [h0]
  have ht : (4,0) ∈ P.target := he0 ▸ P.map_source hs
  have hPinv : AnalyticAt ℝ P.symm ((4,0) : ℝ × Field) := by
    rw [← he0]
    exact P.analyticAt_symm' hs hG hGT.hasFDerivAt.fderiv
  let f : ℝ → Field := fun q => (P.symm (q,0)).2
  have hf : AnalyticAt ℝ f 4 := by
    have hpair : AnalyticAt ℝ (fun q : ℝ => (q,(0 : Field))) (4 : ℝ) :=
      analyticAt_id.prod analyticAt_const
    have hsnd : AnalyticAt ℝ (@Prod.snd ℝ Field) (P.symm (4,0)) := analyticAt_snd
    have hb : AnalyticAt ℝ (fun q : ℝ => P.symm (q,(0 : Field))) (4 : ℝ) :=
      AnalyticAt.fun_comp_of_eq hPinv hpair rfl
    exact AnalyticAt.fun_comp_of_eq hsnd hb rfl
  have hstart : f 4 = z := congrArg Prod.snd (he0 ▸ P.left_inv hs)
  have htarget : ∀ᶠ q : ℝ in 𝓝 4, ((q,0) : ℝ × Field) ∈ P.target :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually (P.open_target.mem_nhds ht)
  refine ⟨f, hf, hstart, htarget.mono ?_, ?_⟩
  · intro q hq
    have hp := P.right_inv hq
    change ((P.symm (q,0)).1, F (P.symm (q,0))) = (q,0) at hp
    have hp₁ := congrArg (@Prod.fst ℝ Field) hp
    have hp₂ := congrArg (@Prod.snd ℝ Field) hp
    have heq : P.symm (q,0) = (q,f q) := Prod.ext hp₁ rfl
    exact (congrArg F heq).symm.trans hp₂
  · filter_upwards [P.open_source.mem_nhds hs] with p hp hzero
    have heq : P p = (p.1,0) := by change (p.1,F p) = _; rw [hzero]
    exact (congrArg Prod.snd (heq ▸ P.left_inv hp)).symm

/-- The analytic local branch captures every nearby solution. -/
theorem analytic_branch {F : ℝ × Field → Field} {z : Field}
    (ha : AnalyticAt ℝ F (4,z)) (h0 : F (4,z) = 0)
    (hd : Function.Bijective (fderiv ℝ (fun w => F (4,w)) z)) :
    ∃ f : ℝ → Field, AnalyticAt ℝ f 4 ∧ f 4 = z ∧
      ∀ᶠ p : ℝ × Field in 𝓝 (4,z), F p = 0 → p.2 = f p.1 := by
  obtain ⟨f, hf, hz, _, hu⟩ := analytic_branch_exists ha h0 hd
  exact ⟨f, hf, hz, hu⟩

end
end Tf77
