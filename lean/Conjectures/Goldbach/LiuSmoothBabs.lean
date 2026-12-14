import Mathlib
import Conjectures.Goldbach.GmSmoothedExplicitFormula

namespace Conjectures.Goldbach.LiuSmoothBabs_aux
open Complex MeasureTheory Set GoldbachR581 DirichletCharacter Filter Topology
open scoped ContDiff
noncomputable section
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma order {z : ℂ} (hz : z.re ∈ Ioo (0:ℝ) 1) :
    (dirichletOrder χ z : ℂ) = ((analyticOrderAt χ.completedLFunction z).toNat : ℂ) := by
  have ha : AnalyticAt ℂ χ.LFunction z :=
    analyticAt_dirichletL_of_regular_parameter (.inl (by
      intro h; have := hz.2; norm_num [h] at this))
  have hg : Differentiable ℂ (fun w => (χ.gammaFactor w)⁻¹) := by
    rcases χ.even_or_odd with he | ho
    · simp_rw [he.gammaFactor_def]
      exact differentiable_Gammaℝ_inv
    · simp_rw [ho.gammaFactor_def]
      exact differentiable_Gammaℝ_inv.comp (differentiable_id.add_const 1)
  have hn := gammaFactor_ne_zero_of_re_pos χ hz.1
  have hag : AnalyticAt ℂ χ.gammaFactor z := by
    have hgi : AnalyticAt ℂ χ.gammaFactor⁻¹ z := hg.analyticAt z
    simpa using hgi.inv (inv_ne_zero hn)
  have he : χ.completedLFunction =ᶠ[𝓝 z] χ.LFunction * χ.gammaFactor := by
    filter_upwards [isOpen_lt (continuous_const (y := (0:ℝ))) Complex.continuous_re |>.mem_nhds hz.1] with w hw
    have hw' : 0 < w.re := hw
    exact (div_eq_iff (gammaFactor_ne_zero_of_re_pos χ hw')).mp
      (χ.LFunction_eq_completed_div_gammaFactor w (.inl (by intro e; simp [e] at hw'))).symm
  rw [analyticOrderAt_congr he, analyticOrderAt_mul ha hag, hag.analyticOrderAt_eq_zero.mpr hn, add_zero]
  have hn' := meromorphicOrderAt_dirichletL_ne_top χ z
  rw [ha.meromorphicOrderAt_eq] at hn'
  have hfin : analyticOrderAt χ.LFunction z ≠ ⊤ := fun ht => hn' (by simp [ht])
  have hi : dirichletOrder χ z = (analyticOrderNatAt χ.LFunction z : ℤ) := by
    apply WithTop.coe_injective
    rw [dirichletOrder_spec, ha.meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt hfin]
    simp
  rw [hi, Int.cast_natCast]
  rfl

lemma log_support {W : ℝ → ℂ} (hc : HasCompactSupport W) (hs : tsupport W ⊆ Ioi 0) :
    HasCompactSupport (fun t => W (Real.exp t)) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (hc.isCompact.image_of_continuousOn (Real.continuousOn_log.mono fun x hx =>
      show x ≠ 0 from (show 0 < x from hs hx).ne')) ?_
  intro t ht
  exact ⟨Real.exp t,subset_tsupport W ht,Real.log_exp t⟩

lemma real_sum {H : ℝ → ℝ} (h : ContDiff ℝ ∞ H) (hc : HasCompactSupport H) :
    Summable (fun z => ‖dirichletCriticalZeroTerm χ (laplaceTransform H) z‖) := by
  obtain ⟨a,ha⟩ := hc.isCompact.bddBelow
  obtain ⟨b,hb⟩ := hc.isCompact.bddAbove
  exact summable_norm_laplace_dirichletCriticalZero χ h (a := a) (b := b)
    (fun _ hx => ⟨ha hx,hb hx⟩)

lemma real_int {H : ℝ → ℝ} (h : Continuous H) (hc : HasCompactSupport H) (z : ℂ) :
    Integrable (fun t : ℝ => (H t:ℂ)*cexp (z*t)) := by
  apply Continuous.integrable_of_hasCompactSupport (by fun_prop)
  exact (hc.comp_left (g := fun x : ℝ => (x:ℂ)) ofReal_zero).mul_right

lemma split_mellin {W : ℝ → ℂ} (h : Continuous W) (hc : HasCompactSupport W)
    (hs : tsupport W ⊆ Ioi 0) (z : ℂ) :
    mellin W z = laplaceTransform (fun t => (W (Real.exp t)).re) z +
      laplaceTransform (fun t => (W (Real.exp t)).im) z * I := by
  have hk := log_support hc hs
  have hu := h.comp Real.continuous_exp
  have hr := real_int (Complex.continuous_re.comp hu) (hk.comp_left (g := re) rfl) z
  have hi := real_int (Complex.continuous_im.comp hu) (hk.comp_left (g := im) rfl) z
  simp only [Function.comp_apply] at hr hi
  rw [mellin, ← integral_comp_exp, laplaceTransform, laplaceTransform, ← integral_mul_const,
    ← integral_add hr (hi.mul_const I)]
  apply integral_congr_ae
  filter_upwards with t
  have ht : (Real.exp t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  simp only [Complex.real_smul, smul_eq_mul, cpow_def_of_ne_zero ht, ← ofReal_log (Real.exp_pos t).le,
    Real.log_exp, ← mul_assoc]
  rw [ofReal_exp, ← Complex.exp_add]
  rw [show (t:ℂ) + t * (z-1) = z*t by ring]
  linear_combination cexp (z*t) * (re_add_im (W (Real.exp t))).symm

lemma summable_mellin {W : ℝ → ℂ} (h : ContDiff ℝ ∞ W) (hc : HasCompactSupport W)
    (hs : tsupport W ⊆ Ioi 0) :
    Summable fun z => ‖dirichletCriticalZeroTerm χ (mellin W) z‖ := by

  have hk := log_support hc hs
  have hu := h.comp Real.contDiff_exp
  have hr := real_sum χ (reCLM.contDiff.comp hu) (hk.comp_left (g := re) rfl)
  have hi := real_sum χ (imCLM.contDiff.comp hu) (hk.comp_left (g := im) rfl)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => ?_) (hr.add hi)
  simp only [dirichletCriticalZeroTerm]
  split_ifs
  · rw [split_mellin h.continuous hc hs, mul_add, ← mul_assoc]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_mul _ I, norm_I, mul_one]
    exact le_rfl
  · simp

def line (t : ℝ) : ℂ := 1/2 + (t:ℂ)*I

lemma line_inj : Function.Injective line := by
  intro x y h
  simpa [line] using congrArg im h

lemma summable_line {W : ℝ → ℂ} (h : ContDiff ℝ ∞ W) (hc : HasCompactSupport W)
    (hs : tsupport W ⊆ Ioi 0) (a : ℝ) (n : ℕ) :
    Summable fun t : ℝ => ‖if χ.completedLFunction (line t) = 0 then
      ((analyticOrderAt χ.completedLFunction (line t)).toNat:ℂ)*mellin W (line t)*
        cexp (((a*t*Real.log n:ℝ):ℂ)*I) else (0:ℂ)‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun t => ?_)
    ((summable_mellin χ h hc hs).comp_injective line_inj)
  have ht : (line t).re ∈ Ioo (0:ℝ) 1 := by norm_num [line,Set.mem_Ioo]
  simp only [Function.comp_apply,dirichletCriticalZeroTerm,ite_eq_left ht,order χ ht]
  split_ifs
  · rw [norm_mul _ (cexp _), norm_exp_ofReal_mul_I, mul_one]
  · rw [norm_zero]; exact norm_nonneg _

end
end Conjectures.Goldbach.LiuSmoothBabs_aux

theorem Conjectures.Goldbach.LiuSmoothBabs : (by
  classical
  exact
    let GRH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ s : ℂ,
      0<s.re → s.re<1 → χ.LFunction s=0 → s.re=1/2
    let Good := fun W : ℝ → ℂ => ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) W ∧ HasCompactSupport W ∧ tsupport W ⊆ Set.Ioi 0
    let Small := fun W : ℝ → ℂ => Good W ∧ tsupport W ⊆ Set.Ioo 0 1
    let D := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in (0:ℝ)..y, W u*star (W (y-u))
    let J := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in Set.Ioi (0:ℝ), W (u+y)*star (W u)
    let f := fun (W : ℝ → ℂ) (t : ℝ) => mellin W ((1/2:ℂ)+(t:ℂ)*Complex.I)
    let term := fun (W : ℝ → ℂ) (a : ℝ) (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (γ : ℝ) =>
      let s := (1/2:ℂ)+(γ:ℂ)*Complex.I
      letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
      let L := χ.primitiveCharacter.completedLFunction
      if L s=0 then ((analyticOrderAt L s).toNat:ℂ)*f W γ*Complex.exp (((a*γ*Real.log N:ℝ):ℂ)*Complex.I) else 0
    let K := fun (W : ℝ → ℂ) (a : ℝ) (N : ℕ) [NeZero N] =>
      (2/(N.totient:ℝ))*∑ χ : DirichletCharacter ℂ N, if χ (-1:ZMod N) = -1 then ‖∑' γ : ℝ, term W a N χ γ‖^2 else 0
    let main := fun (W : ℝ → ℂ) (a : ℝ) (N : ℕ) =>
      a*Real.log N*(∫ u in Set.Ioi (0:ℝ), ‖W u‖^2) + (∫ u in Set.Ioi (0:ℝ), ‖W u‖^2*Real.log u)
    GRH → ∀ W, Good W → ∀ (a : ℝ) (n : ℕ) [NeZero n], 2<n → ∀ χ : DirichletCharacter ℂ n,
     χ (-1:ZMod n) = -1 → Summable (fun γ => ‖term W a n χ γ‖)) := by
  intro GRH Good Small D J f term K main _ W hW a n _ _ χ _
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  exact Conjectures.Goldbach.LiuSmoothBabs_aux.summable_line χ.primitiveCharacter
    hW.1 hW.2.1 hW.2.2 a n
