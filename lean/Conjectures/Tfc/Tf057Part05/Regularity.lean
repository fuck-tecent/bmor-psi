import Conjectures.Tfc.Tf057Part05.Compactness

section
open MeasureTheory Filter Topology Set Metric TfcTf000
open TfcTf000.BoundaryScalar
open scoped ENNReal
noncomputable section
namespace Control057

variable {N : ℕ} {α : ℝ}

variable {v : P} {s : Y} {t : ℝ}

variable {T : E →L[ℝ] E}

def mult (D : E) : Y →L[ℝ] Y :=
  ((ContinuousLinearMap.mul ℝ E D).comp (ContinuousLinearMap.fst ℝ E ℝ)).prod
    (ContinuousLinearMap.snd ℝ E ℝ)

theorem mult_apply (D : E) (d : Y) : mult D d = (D*d.1,d.2) := rfl

theorem mult_inverse (D : E) (hd : ∀ r, D r ≠ 0) :
    ∃ J : Y →L[ℝ] Y, (∀ d, J (mult D d) = d) ∧ (∀ d, mult D (J d) = d) := by
  let E' : E := ⟨fun r => (D r)⁻¹,D.continuous.inv₀ hd⟩
  have h : D*E' = 1 := by
    ext r
    exact mul_inv_cancel₀ (hd r)
  have h' : E'*D = 1 := by rw [mul_comm,h]
  refine ⟨mult E',?_,?_⟩
  · intro d
    rw [mult_apply,mult_apply]
    exact Prod.ext (show E' * (D*d.1) = d.1 by rw [← mul_assoc,h',one_mul]) rfl
  · intro d
    rw [mult_apply,mult_apply]
    exact Prod.ext (show D * (E'*d.1) = d.1 by rw [← mul_assoc,h,one_mul]) rfl

theorem mult_bijective (D : E) (hd : ∀ r, D r ≠ 0) : Function.Bijective (mult D) := by
  obtain ⟨J,h1,h2⟩ := mult_inverse D hd
  exact ⟨Function.LeftInverse.injective (g:=J) h1,Function.RightInverse.surjective (g:=J) h2⟩

theorem resolvent (C : Y →L[ℝ] Y) (hc : IsCompactOperator C)
    (he : ∀ d : Y, C d = d → d = 0) : Function.Bijective (fun d => d - C d) := by
  rcases hc.hasEigenvalue_or_mem_resolventSet (one_ne_zero : (1:ℝ) ≠ 0) with h|h
  · obtain ⟨d,hd⟩ := h.exists_hasEigenvector
    have heq : C d = (1:ℝ) • d := hd.apply_eq_smul
    rw [one_smul] at heq
    exact (hd.2 (he d heq)).elim
  · rw [spectrum.mem_resolventSet_iff,map_one,ContinuousLinearMap.isUnit_iff_bijective] at h
    exact h

theorem fredholm (D : E) (hd : ∀ r, D r ≠ 0) (R : Y →L[ℝ] Y)
    (hr : IsCompactOperator R) (he : ∀ d, mult D d - R d = 0 → d = 0) :
    Function.Bijective (mult D - R : Y →L[ℝ] Y) := by
  obtain ⟨J,_,hJ⟩ := mult_inverse D hd
  let C := J.comp R
  have hc : IsCompactOperator C := hr.clm_comp J
  have hf (d : Y) : mult D (d-C d) = mult D d - R d := by
    rw [map_sub]
    exact congrArg (mult D d - ·) (hJ _)
  have hb := resolvent C hc (fun d h => he d (by rw [← hf,h,sub_self,map_zero]))
  have eq : ⇑(mult D-R : Y →L[ℝ] Y) = (mult D) ∘ (fun d => d-C d) :=
    funext fun d => (hf d).symm
  rw [eq]
  exact (mult_bijective D hd).comp hb

def evaluation : E →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ (atI 1)

def correction (T : E →L[ℝ] E) (s : Y) : Y →L[ℝ] Y :=
  let π := ContinuousLinearMap.fst ℝ E ℝ
  let σ := ContinuousLinearMap.snd ℝ E ℝ
  (s.2 • (T.comp π) + σ.smulRight (T s.1)).prod (σ - evaluation.comp π)

theorem correction_compact (ht : IsCompactOperator T) (s : Y) :
    IsCompactOperator (correction T s) := by
  let π := ContinuousLinearMap.fst ℝ E ℝ
  let σ := ContinuousLinearMap.snd ℝ E ℝ
  let ι := ContinuousLinearMap.inl ℝ E ℝ
  let κ := ContinuousLinearMap.inr ℝ E ℝ
  have hc : IsCompactOperator (id : ℝ → ℝ) := isCompactOperator_id
  have h1 : IsCompactOperator (fun d : Y => s.2 • T d.1) := (ht.comp_clm π).smul s.2
  have h2 : IsCompactOperator (fun d : Y => d.2 • T s.1) :=
    (hc.comp_clm σ).clm_comp ((ContinuousLinearMap.id ℝ ℝ).smulRight (T s.1))
  have h3 : IsCompactOperator (fun d : Y => d.2 - d.1 (atI 1)) :=
    hc.comp_clm (σ - evaluation.comp π)
  have h := ((h1.add h2).clm_comp ι).add (h3.clm_comp κ)
  have eq : ⇑(correction T s) = (ι ∘ ((fun d : Y => s.2 • T d.1) +
      (fun d : Y => d.2 • T s.1))) + (κ ∘ (fun d : Y => d.2-d.1 (atI 1))) := by
    funext d
    change (s.2 • T d.1 + d.2 • T s.1,d.2-d.1 (atI 1)) =
      (s.2 • T d.1 + d.2 • T s.1,0) + (0,d.2-d.1 (atI 1))
    simp
  rw [eq]
  exact h

theorem Shape.slope (hs : Shape s) (hv : Valid v) :
    ∃ D : E, (∀ r, D r ≠ 0) ∧ ∀ r, D r = deriv (F v) (s.1 r) := by
  have hc : Continuous (fun r => deriv (F v) (s.1 r)) := by
    simp_rw [fun r => F_deriv v (hs.positive r)]
    exact (continuous_const.mul (s.1.continuous.rpow_const
      (fun r => Or.inl (hs.positive r).ne'))).add (continuous_const.mul
        (s.1.continuous.rpow_const (fun r => Or.inl (hs.positive r).ne')))
  exact ⟨⟨_,hc⟩,fun r => (hv.deriv_pos (hs.floor r)).ne',fun _ => rfl⟩

theorem kernel_exists (hv : Valid v) (hs : Shape s) (ht : IsCompactOperator T)
    (hno : ¬iso T v s) : ∃ d : Y, d ≠ 0 ∧ eqB T v s d 0 := by
  obtain ⟨D,hd,hD⟩ := hs.slope hv
  let L := mult D - correction T s
  have he (d : Y) : eqB T v s d (L d) := by
    constructor
    · intro r
      change D r*d.1 r-(s.2*T d.1 r+d.2*T s.1 r) = _
      rw [hD]
      ring
    · change d.2-(d.2-d.1 (atI 1)) = _
      ring
  by_contra hn
  apply hno
  have hb : Function.Bijective L := by
    refine fredholm D hd _ (correction_compact ht s) ?_
    intro d hd'
    by_contra hd0
    have hl : L d = 0 := hd'
    exact hn ⟨d,hd0,hl ▸ he d⟩
  exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hb.1)
    (LinearMap.range_eq_top.mpr hb.2),he⟩

end Control057
end
end

section
open MeasureTheory Filter Topology Set Metric TfcTf000
open TfcTf000.BoundaryScalar
open scoped ENNReal
noncomputable section
namespace Control057

variable {N : ℕ} {α : ℝ}

variable {v : P} {s : Y} {t : ℝ}

abbrev Z := P × Y
variable {T : E →L[ℝ] E}

def guardLog : C(ℝ,ℝ) := ⟨fun x => Real.log (max (1/2:ℝ) x),
  (continuous_const.max continuous_id).log fun _ =>
    (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (le_max_left _ _)).ne'⟩

def toLog (s : Y) : Y := (guardLog.comp s.1,s.2)
def fromLog (w : Y) : Y := (expo 1 w.1,w.2)

theorem fromLog_apply (w : Y) (r : Segment) : (fromLog w).1 r = Real.exp (w.1 r) := by
  change expo 1 w.1 r = _
  rw [expo_apply,one_mul]

theorem fromLog_pos (w : Y) (r : Segment) : 0 < (fromLog w).1 r :=
  (fromLog_apply w r).symm ▸ Real.exp_pos _

theorem toLog_cont : Continuous toLog := by
  have h : Continuous (fun t : Y => guardLog.comp t.1) :=
    ContinuousMap.continuous_of_continuous_uncurry _
      (guardLog.continuous.comp (continuous_fst.fst.eval continuous_snd))
  exact h.prodMk continuous_snd

theorem fromLog_analytic (w : Y) : AnalyticAt ℝ fromLog w := by
  have h1 : AnalyticAt ℝ (fun t : Y => t.1) w := (ContinuousLinearMap.fst ℝ E ℝ).analyticAt _
  have h2 : AnalyticAt ℝ (fun t : Y => t.2) w := (ContinuousLinearMap.snd ℝ E ℝ).analyticAt _
  exact ((expo_analytic 1 _).comp h1).prod h2

theorem fromLog_toLog (hh : ∀ r, 1/2 ≤ s.1 r) : fromLog (toLog s) = s := by
  refine Prod.ext ?_ rfl
  ext r
  rw [fromLog_apply]
  change Real.exp (Real.log (max (1/2) (s.1 r))) = _
  rw [max_eq_right (hh r),Real.exp_log ((by norm_num : (0:ℝ)<1/2).trans_le (hh r))]

theorem Shape.toLog_eq (hs : Shape s) : fromLog (toLog s) = s :=
  fromLog_toLog (fun r => (by norm_num : (1:ℝ)/2 ≤ 1).trans (hs.floor r))

theorem Shape.toLog_near (hs : Shape s) :
    ∀ᶠ u in 𝓝 s, fromLog (toLog u) = u := by
  filter_upwards [(continuous_fst.tendsto s).eventually
    (Metric.ball_mem_nhds s.1 (by norm_num : (0:ℝ)<1/2))] with u hu
  apply fromLog_toLog
  intro r
  have h : dist (u.1 r) (s.1 r) < 1/2 := (ContinuousMap.dist_apply_le_dist r).trans_lt hu
  rw [Real.dist_eq,abs_lt] at h
  linarith only [h.1,hs.floor r]

theorem fromLog_inj : Function.Injective fromLog := by
  intro x y hxy
  have hy := congrArg Prod.snd hxy
  refine Prod.ext ?_ hy
  ext r
  apply Real.exp_injective
  rw [← fromLog_apply,← fromLog_apply,hxy]

def nonlinear (v : P) (w : E) : E :=
  mix v • expo (v.1-1) w + (1-mix v) • expo (v.2-1) w

def residual (T : E →L[ℝ] E) (z : Z) : Z :=
  (z.1,nonlinear z.1 z.2.1 - z.2.2 • T (fromLog z.2).1,
    evaluation (fromLog z.2).1 - 1)

theorem expo_as_pow (w : Y) (p : ℝ) (r : Segment) :
    expo p w.1 r = (fromLog w).1 r ^ p := by
  rw [expo_apply,fromLog_apply,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,mul_comm]

theorem nonlinear_eval (v : P) (w : Y) (r : Segment) :
    nonlinear v w.1 r = F v ((fromLog w).1 r) := by
  change mix v * expo (v.1-1) w.1 r + (1-mix v)*expo (v.2-1) w.1 r = _
  rw [expo_as_pow,expo_as_pow]
  rfl

theorem residual_iff (T : E →L[ℝ] E) (v : P) (w : Y) (h : 0 < w.2) :
    residual T (v,w) = (v,0) ↔ stat T v (fromLog w) := by
  have hfst : (residual T (v,w)).2.1 = nonlinear v w.1 - w.2 • T (fromLog w).1 := rfl
  have hsnd : (residual T (v,w)).2.2 = (fromLog w).1 (atI 1)-1 := rfl
  constructor
  · intro he
    rw [he] at hfst hsnd
    refine ⟨h,fun r => ⟨fromLog_pos w r,?_⟩,sub_eq_zero.mp hsnd.symm⟩
    rw [← nonlinear_eval,sub_eq_zero.mp hfst.symm]
    rfl
  · intro he
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · rw [hfst]
      apply sub_eq_zero.mpr
      ext r
      rw [nonlinear_eval]
      exact (he.2.1 r).2
    · rw [hsnd,he.2.2,sub_self]
      rfl

theorem residual_analytic (T : E →L[ℝ] E) (z : Z) (hv : Valid z.1) :
    AnalyticAt ℝ (residual T) z := by
  have hp : AnalyticAt ℝ (fun x : Z => x.1) z := (ContinuousLinearMap.fst ℝ P Y).analyticAt _
  have hy : AnalyticAt ℝ (fun x : Z => x.2) z := (ContinuousLinearMap.snd ℝ P Y).analyticAt _
  have h1 : AnalyticAt ℝ (fun x : Z => x.1.1) z :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt _).comp hp
  have h2 : AnalyticAt ℝ (fun x : Z => x.1.2) z :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt _).comp hp
  have hf : AnalyticAt ℝ (fun x : Z => x.2.1) z :=
    ((ContinuousLinearMap.fst ℝ E ℝ).analyticAt _).comp hy
  have hl : AnalyticAt ℝ (fun x : Z => x.2.2) z :=
    ((ContinuousLinearMap.snd ℝ E ℝ).analyticAt _).comp hy
  have hone : AnalyticAt ℝ (fun _ : Z => (1:ℝ)) z := analyticAt_const
  have hm : AnalyticAt ℝ (fun x : Z => mix x.1) z :=
    (h1.mul (h2.sub hone)).div (h2.sub h1) (sub_pos.mpr (hv.2.1.trans hv.2.2)).ne'
  have hex (a : Z → ℝ) (ha : AnalyticAt ℝ a z) :
      AnalyticAt ℝ (fun x : Z => expo (a x) x.2.1) z :=
    (NormedSpace.exp_analytic (𝕂:=ℝ) _).comp (ha.smul hf)
  have hg : AnalyticAt ℝ (fun x : Z => nonlinear x.1 x.2.1) z :=
    (hm.smul (hex _ (h1.sub hone))).add ((hone.sub hm).smul (hex _ (h2.sub hone)))
  have hE := hex _ hone
  have ht : AnalyticAt ℝ (fun x : Z => T (fromLog x.2).1) z :=
    (T.analyticAt _).comp hE
  have hj : AnalyticAt ℝ (fun x : Z => evaluation (fromLog x.2).1) z :=
    (evaluation.analyticAt _).comp hE
  exact hp.prod ((hg.sub (hl.smul ht)).prod (hj.sub hone))

end Control057
end
end

section
open MeasureTheory Filter Topology Set Metric TfcTf000
open TfcTf000.BoundaryScalar
open scoped ENNReal
noncomputable section
namespace Control057

variable {N : ℕ} {α : ℝ}

variable {v : P} {s : Y} {t : ℝ}

variable {T : E →L[ℝ] E} {w : Y}

theorem eqB.unique {d u u' : Y} (hu : eqB T v s d u) (hu' : eqB T v s d u') : u = u' := by
  refine Prod.ext ?_ (hu.2.trans hu'.2.symm)
  ext r
  exact (hu.1 r).trans (hu'.1 r).symm

theorem slope_times_exp (v : P) (w : Y) (r : Segment) :
    deriv (F v) ((fromLog w).1 r) * (fromLog w).1 r =
      mix v*(v.1-1)*expo (v.1-1) w.1 r + (1-mix v)*(v.2-1)*expo (v.2-1) w.1 r := by
  have hp := fromLog_pos w r
  rw [F_deriv v hp,add_mul,mul_assoc (_ * (v.1-1)),mul_assoc (_ * (v.2-1)),
    ← Real.rpow_add_one hp.ne',← Real.rpow_add_one hp.ne',expo_as_pow,expo_as_pow,
    show v.1-2+1=v.1-1 by ring,show v.2-2+1=v.2-1 by ring]

theorem residual_fst (T : E →L[ℝ] E) (hv : Valid v) (w : Y) (d : Z) :
    (fderiv ℝ (residual T) (v,w) d).1 = d.1 := by
  have hd := (residual_analytic T (v,w) hv).differentiableAt.hasFDerivAt.fst
  have hf : HasFDerivAt (fun z : Z => (residual T z).1)
      (ContinuousLinearMap.fst ℝ P Y) (v,w) := (ContinuousLinearMap.fst ℝ P Y).hasFDerivAt
  exact DFunLike.congr_fun (hd.unique hf) d

theorem fromLog_deriv (w : Y) :
    HasFDerivAt (fun y => (fromLog y).1)
      ((ContinuousLinearMap.mul ℝ E (fromLog w).1).comp (ContinuousLinearMap.fst ℝ E ℝ)) w := by
  have hd := (expo_deriv 1 w.1).comp w (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt
  rw [one_smul] at hd
  exact hd

set_option maxHeartbeats 500000 in
theorem residual_partial (T : E →L[ℝ] E) (hv : Valid v) (w d : Y) :
    eqB T v (fromLog w) (mult (fromLog w).1 d) (fderiv ℝ (residual T) (v,w) (0,d)).2 := by
  let L := (0 : Y →L[ℝ] P).prod (ContinuousLinearMap.id ℝ Y)
  have hi : HasFDerivAt (fun y : Y => (v,y)) L w :=
    (hasFDerivAt_const v w).prodMk (hasFDerivAt_id _)
  have hres := (residual_analytic T (v,w) hv).differentiableAt.hasFDerivAt
  have hz := (hres.comp w hi).snd
  have hd := fromLog_deriv w
  have h1 := (expo_deriv (v.1-1) w.1).comp w (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt
  have h2 := (expo_deriv (v.2-1) w.1).comp w (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt
  have hq := (h1.const_smul (mix v)).add (h2.const_smul (1-mix v))
  have hr := (ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt.smul (T.hasFDerivAt.comp w hd)
  have hj := (evaluation.hasFDerivAt.comp w hd).sub_const 1
  have he := DFunLike.congr_fun (hz.unique ((hq.sub hr).prodMk hj)) d
  change (fderiv ℝ (residual T) (v,w) (0,d)).2 =
    (mix v • (((v.1-1) • expo (v.1-1) w.1) * d.1) +
    (1-mix v) • (((v.2-1) • expo (v.2-1) w.1) * d.1) -
    (w.2 • T ((fromLog w).1*d.1) + d.2 • T (fromLog w).1),
    evaluation ((fromLog w).1*d.1)) at he
  rw [he]
  refine ⟨?_,rfl⟩
  intro r
  change mix v * ((v.1-1) * expo (v.1-1) w.1 r * d.1 r) +
    (1-mix v) * ((v.2-1) * expo (v.2-1) w.1 r * d.1 r) -
    (w.2 * T ((fromLog w).1*d.1) r + d.2 * T (fromLog w).1 r) =
    deriv (F v) ((fromLog w).1 r) * ((fromLog w).1 r * d.1 r) -
      w.2 * T ((fromLog w).1*d.1) r - d.2 * T (fromLog w).1 r
  rw [← mul_assoc (deriv _ _),slope_times_exp]
  ring

theorem block_iff (L : Z →L[ℝ] Z) (hfst : ∀ d, (L d).1 = d.1) :
    Function.Bijective L ↔ Function.Bijective (fun d : Y => (L (0,d)).2) := by
  constructor
  · intro h
    constructor
    · intro d e hde
      have he : L (0,d) = L (0,e) := Prod.ext (by rw [hfst,hfst]) hde
      exact congrArg Prod.snd (h.1 he)
    · intro d
      obtain ⟨z,hz⟩ := h.2 (0,d)
      have he : (0,z.2) = z := Prod.ext ((congrArg Prod.fst hz.symm).trans (hfst z)) rfl
      exact ⟨z.2,by dsimp only; rw [he,hz]⟩
  · intro hsnd
    constructor
    · intro z w h
      have h1 : z.1 = w.1 := (hfst z).symm.trans ((congrArg Prod.fst h).trans (hfst w))
      have h0 : (0,z.2-w.2) = z-w := Prod.ext (by simp [h1]) rfl
      have h2 : z.2-w.2 = 0 := by
        apply hsnd.1
        dsimp only
        rw [h0,map_sub,h,sub_self,show ((0:P),(0:Y)) = 0 from rfl,map_zero]
      exact Prod.ext h1 (sub_eq_zero.mp h2)
    · rintro ⟨b,x⟩
      obtain ⟨d,hd⟩ := hsnd.2 (x-(L (b,0)).2)
      refine ⟨(0,d)+(b,0),Prod.ext ?_ ?_⟩
      · rw [hfst]
        simp
      · dsimp only at hd
        rw [map_add,Prod.snd_add,hd,sub_add_cancel]

theorem residual_iso (T : E →L[ℝ] E) (hv : Valid v) (w : Y) :
    Function.Bijective (fderiv ℝ (residual T) (v,w)) ↔ iso T v (fromLog w) := by
  rw [block_iff _ (residual_fst T hv w)]
  let A := mult (fromLog w).1
  let L := (ContinuousLinearMap.snd ℝ P Y).comp
    ((fderiv ℝ (residual T) (v,w)).comp (ContinuousLinearMap.inr ℝ P Y))
  have he (d : Y) : eqB T v (fromLog w) (A d) (L d) := residual_partial T hv w d
  have ha : Function.Bijective A := mult_bijective _ (fun r => (fromLog_pos w r).ne')
  constructor
  · intro hL
    let i := ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr ha.1)
      (LinearMap.range_eq_top.mpr ha.2)
    let j := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hL.1)
      (LinearMap.range_eq_top.mpr hL.2)
    refine ⟨i.symm.trans j,fun d => ?_⟩
    have hg := he (i.symm d)
    change eqB T v (fromLog w) (i (i.symm d)) (j (i.symm d)) at hg
    rw [i.apply_symm_apply] at hg
    exact hg
  · rintro ⟨i,hi⟩
    have hL : ⇑L = i ∘ A := funext fun d => (he d).unique (hi _)
    change Function.Bijective L
    rw [hL]
    exact i.bijective.comp ha

end Control057
end
end

section
open MeasureTheory Filter Topology Set Metric TfcTf000
open TfcTf000.BoundaryScalar
open scoped ENNReal
noncomputable section
namespace Control057

variable {N : ℕ} {α : ℝ}

variable {v : P} {s : Y} {t : ℝ}

variable {T : E →L[ℝ] E}

theorem inverse_local {H : Z → Z} {z : Z} (ha : AnalyticAt ℝ H z)
    (hb : Function.Bijective (fderiv ℝ H z)) :
    ∃ G : Z → Z, AnalyticAt ℝ G (H z) ∧ G (H z) = z ∧
      (∀ᶠ w in 𝓝 z, G (H w) = w) ∧ (∀ᶠ y in 𝓝 (H z), H (G y) = y) := by
  let i : Z ≃L[ℝ] Z := ContinuousLinearEquiv.ofBijective (fderiv ℝ H z)
    (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)
  have hd : HasStrictFDerivAt H i.toContinuousLinearMap z := ha.hasStrictFDerivAt
  let e : OpenPartialHomeomorph Z Z := hd.toOpenPartialHomeomorph _
  have hz : z ∈ e.source := HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _
  refine ⟨hd.localInverse _ _ _,?_,hd.localInverse_apply_image,hd.eventually_left_inverse,
    hd.eventually_right_inverse⟩
  obtain ⟨p,hp⟩ := ha
  refine (e.hasFPowerSeriesAt_symm hz hp (i:=i) ?_).analyticAt
  apply (continuousMultilinearCurryFin1 ℝ Z Z).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact hp.hasFDerivAt.fderiv.symm

def logPair (z : Z) : Z := (z.1,toLog z.2)

theorem logPair_cont : Continuous logPair :=
  continuous_fst.prodMk (toLog_cont.comp continuous_snd)

theorem iso.log_bijective (hi : iso T v s) (hv : Valid v) (hs : Shape s) :
    Function.Bijective (fderiv ℝ (residual T) (v,toLog s)) := by
  rw [residual_iso T hv,hs.toLog_eq]
  exact hi

theorem iso.stable (hi : iso T v s) (hv : Valid v) (hs : Shape s) :
    ∀ᶠ z in 𝓝 (v,s), Valid z.1 → Shape z.2 → iso T z.1 z.2 := by
  have ha := (residual_analytic T (v,toLog s) hv).fderiv.continuousAt
  have hc := ha.tendsto.comp (logPair_cont.tendsto (v,s))
  have hb := hi.log_bijective hv hs
  have ho : IsOpen (Set.range (fun L : Z ≃L[ℝ] Z => L.toContinuousLinearMap)) :=
    ContinuousLinearEquiv.isOpen
  have hu : fderiv ℝ (residual T) (v,toLog s) ∈
      Set.range (fun L : Z ≃L[ℝ] Z => L.toContinuousLinearMap) :=
    ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr hb.1)
      (LinearMap.range_eq_top.mpr hb.2),rfl⟩
  filter_upwards [hc.eventually (ho.mem_nhds hu)] with z hz
  intro hv' hs'
  obtain ⟨L,hL⟩ := hz
  have hb' : Function.Bijective (fderiv ℝ (residual T) (z.1,toLog z.2)) := by
    change L.toContinuousLinearMap = fderiv ℝ (residual T) (z.1,toLog z.2) at hL
    rw [← hL]
    exact L.bijective
  have ht := (residual_iso T hv' (toLog z.2)).mp hb'
  rwa [hs'.toLog_eq] at ht

theorem local_root (hv : Valid v) (hs : Shape s) (ht : stat T v s) (hi : iso T v s) :
    ∃ f : P → Y, AnalyticAt ℝ f v ∧ f v = s ∧ (∀ᶠ w in 𝓝 v, stat T w (f w)) ∧
      ∀ᶠ z in 𝓝 (v,s), stat T z.1 z.2 → z.2 = f z.1 := by
  have he : residual T (v,toLog s) = (v,0) := by
    rw [residual_iff T v _ (show 0 < (toLog s).2 from hs.pos),hs.toLog_eq]
    exact ht
  obtain ⟨G,hg,hgv,hl,hr⟩ :=
    inverse_local (residual_analytic T (v,toLog s) hv) (hi.log_bijective hv hs)
  rw [he] at hg hgv hr
  let g := fun t : P => G (t,0)
  let f := fun t : P => fromLog (g t).2
  have hj : AnalyticAt ℝ (fun t : P => (t,(0:Y))) v :=
    analyticAt_id.prod analyticAt_const
  have hG : AnalyticAt ℝ g v := hg.comp (f:=fun t : P => (t,(0:Y))) hj
  have hW : AnalyticAt ℝ (fun t => (g t).2) v :=
    ((ContinuousLinearMap.snd ℝ P Y).analyticAt _).comp hG
  have hf : AnalyticAt ℝ f v := (fromLog_analytic _).comp hW
  have hfv : f v = s := by
    change fromLog (G (v,0)).2 = s
    rw [hgv]
    exact hs.toLog_eq
  refine ⟨f,hf,hfv,?_,?_⟩
  · have hpos : ∀ᶠ t in 𝓝 v, 0 < (f t).2 :=
      (continuous_snd.continuousAt.comp hf.continuousAt).eventually_const_lt
        (by rw [Function.comp_apply,hfv]; exact hs.pos)
    filter_upwards [hj.continuousAt.tendsto.eventually hr,hpos] with t ht' hp
    have hh : residual T (g t) = (t,0) := ht'
    have hfst : (g t).1 = t := congrArg Prod.fst hh
    have hpair : (t,(g t).2) = g t := Prod.ext hfst.symm rfl
    exact (residual_iff T t (g t).2 hp).mp ((congrArg (residual T) hpair).trans hh)
  · filter_upwards [(logPair_cont.tendsto (v,s)).eventually hl,
      (continuous_snd.tendsto (v,s)).eventually hs.toLog_near] with z h1 h2
    intro hz
    have he' : residual T (logPair z) = (z.1,0) := by
      apply (residual_iff T z.1 (toLog z.2) hz.1).mpr
      rw [show fromLog (toLog z.2) = z.2 from h2]
      exact hz
    have h' : g z.1 = logPair z := (congrArg G he'.symm).trans h1
    change z.2 = fromLog (g z.1).2
    rw [h']
    exact Eq.symm h2

theorem branch_from_stat (hd : v ∈ D N α) (hv : Valid v) (hs : Shape s)
    (ht : stat T v s) (hi : iso T v s) : ∃ U f, branch N α T v s U f := by
  obtain ⟨f,hf,hfv,he,hl⟩ := local_root hv hs ht hi
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp hl
  obtain ⟨δ,hδ,hδV⟩ := Metric.mem_nhds_iff.mp hV
  let W := ball s δ
  have hw : s ∈ W := mem_ball_self hδ
  have hfw : ∀ᶠ w in 𝓝 v, f w ∈ W :=
    hf.continuousAt.tendsto.eventually (isOpen_ball.mem_nhds (show f v ∈ W by rwa [hfv]))
  have ha : ∀ᶠ w in 𝓝 v, w ∈ U ∧ w ∈ D N α ∧ f w ∈ W ∧ stat T w (f w) ∧
      AnalyticAt ℝ f w := by
    filter_upwards [hU,(D_open N α).mem_nhds hd,hfw,he,hf.eventually_analyticAt]
      with w hu hd' hw' he' hf'
    exact ⟨hu,hd',hw',he',hf'⟩
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp ha
  refine ⟨ball v ε,f,isOpen_ball,mem_ball_self hε,fun _ hw => (hb hw).2.1,
    fun _ hw => (hb hw).2.2.2.2.contDiffAt.contDiffWithinAt,hfv,W,isOpen_ball,hw,?_⟩
  intro w hw'
  have hb' := hb hw'
  refine ⟨hb'.2.2.1,?_⟩
  intro u hu
  constructor
  · exact hUV (a:=(w,u)) ⟨hb'.1,hδV hu⟩
  · rintro rfl
    exact hb'.2.2.2.1

end Control057
end
end

section
open MeasureTheory Filter Topology Set Metric TfcTf000
open TfcTf000.BoundaryScalar
open scoped ENNReal
noncomputable section
namespace Control057

variable {N : ℕ} {α : ℝ}

variable {v : P} {s : Y} {t : ℝ}

variable {e : Space N} {T : E →L[ℝ] E} {U : Set P} {f : P → Y}

theorem actual.branch (ha : actual N α v s) (h : Range N α)
    (he : ‖e‖ = 1) (ht : Kernel N α e T) (hi : iso T v s) :
    ∃ U f, Control057.branch N α T v s U f :=
  branch_from_stat ha.1 (h.valid ha.1) ha.shape (ha.stat h he ht) hi

theorem branch.restrict (hb : branch N α T v s U f) {W : Set P}
    (ho : IsOpen W) (hw : v ∈ W) (hsub : W ⊆ U) : branch N α T v s W f := by
  obtain ⟨_,_,hd,hc,hf,V,hV,hs,he⟩ := hb
  exact ⟨ho,hw,hsub.trans hd,hc.mono hsub,hf,V,hV,hs,fun w h => he w (hsub h)⟩

theorem Range.compact_fiber (h : Range N α) (hd : v ∈ D N α) :
    IsCompact {s | actual N α v s} := by
  have hk := h.compact (K:={v}) isCompact_singleton (singleton_subset_iff.mpr hd)
  have he : {s | actual N α v s} = Prod.snd '' graph N α {v} := by
    ext t
    constructor
    · exact fun hs => ⟨(v,t),⟨rfl,hs⟩,rfl⟩
    · rintro ⟨⟨w,u⟩,⟨hw,hu⟩,rfl⟩
      have hw' : w = v := hw
      subst w
      exact hu
  rw [he]
  exact hk.image continuous_snd

theorem finite_branches (h : Range N α) (hd : v ∈ D N α)
    (he : ‖e‖ = 1) (ht : Kernel N α e T)
    (hi : ∀ s, actual N α v s → iso T v s) :
    ∃ (k : ℕ) (ss : Fin k → Y) (f : Fin k → P → Y) (U : Set P),
      (∀ i, actual N α v (ss i) ∧ branch N α T v (ss i) U (f i)) ∧
      (∀ w ∈ U, ∀ t, actual N α w t → ∃ i, t=f i w) ∧ IsOpen U ∧ v ∈ U := by
  classical
  let A := {s | actual N α v s}
  have hb (s : A) : ∃ U f, branch N α T v s.val U f :=
    actual.branch s.property h he ht (hi _ s.property)
  choose W g hg using hb
  have chart (s : A) : ∃ V, IsOpen V ∧ s.val ∈ V ∧
      ∀ w ∈ W s, ∀ u ∈ V, actual N α w u → u = g s w := by
    obtain ⟨V,hV,hsv,hvw⟩ := (hg s).2.2.2.2.2
    exact ⟨V,hV,hsv,fun w hw u hu ha => ((hvw w hw).2 u hu).mp (ha.stat h he ht)⟩
  choose V ho hm hu using chart
  have hc : A ⊆ ⋃ i, V i := fun s hs => mem_iUnion.mpr ⟨⟨s,hs⟩,hm _⟩
  obtain ⟨b,hb⟩ := (h.compact_fiber hd).elim_finite_subcover V ho hc
  let I := fun i : Fin b.card => (b.equivFin.symm i).val
  have hcover (t : Y) (ha : actual N α v t) : ∃ i, t ∈ V (I i) := by
    obtain ⟨s,hs,ht⟩ := mem_iUnion₂.mp (hb ha)
    refine ⟨b.equivFin ⟨s,hs⟩,?_⟩
    rwa [show I (b.equivFin ⟨s,hs⟩) = s by simp [I]]
  have hn : ∀ᶠ w in 𝓝 v, ∀ t, actual N α w t → ∃ i, t = g (I i) w := by
    refine h.nearby hd ?_
    intro s hs P' S' hp hs' ha
    obtain ⟨i,his⟩ := hcover s hs
    have hw := (hg (I i)).1.mem_nhds (hg (I i)).2.1
    filter_upwards [hp.eventually hw,hs'.eventually ((ho _).mem_nhds his)] with j hw' hj
    exact ⟨i,hu _ _ hw' _ hj (ha j)⟩
  have hw : ∀ᶠ w in 𝓝 v, ∀ i, w ∈ W (I i) :=
    eventually_all.mpr fun i => (hg (I i)).1.mem_nhds (hg (I i)).2.1
  obtain ⟨δ,hδ,hb'⟩ := Metric.mem_nhds_iff.mp (hw.and hn)
  refine ⟨b.card,fun i => (I i).val,fun i => g (I i),ball v δ,?_,
    fun _ hw => (hb' hw).2,isOpen_ball,mem_ball_self hδ⟩
  intro i
  exact ⟨(I i).property,(hg _).restrict isOpen_ball (mem_ball_self hδ)
    (fun _ hw => (hb' hw).1 i)⟩

theorem open_good (h : Range N α) (he : ‖e‖ = 1) (ht : Kernel N α e T) :
    IsOpen (good N α T) := by
  rw [isOpen_iff_mem_nhds]
  rintro v ⟨hd,s,hs,hi,hu⟩
  obtain ⟨U,f,hU,hv,_,_,_,V,hV,hsv,hb⟩ := hs.branch h he ht hi
  have hn : ∀ᶠ w in 𝓝 v, ∀ t, actual N α w t → iso T w t ∧ t=f w := by
    refine h.nearby hd ?_
    intro t ha P' S' hp hst hc
    have heq := hu t ha
    subst t
    have hr := hi.stable (h.valid hd) hs.shape
    filter_upwards [(hp.prodMk_nhds hst).eventually hr,hp.eventually (hU.mem_nhds hv),
      hst.eventually (hV.mem_nhds hsv)] with j hj hjp hjs
    exact ⟨hj (h.valid (hc j).1) (hc j).shape,
      ((hb _ hjp).2 _ hjs).mp ((hc j).stat h he ht)⟩
  filter_upwards [hn,(D_open N α).mem_nhds hd] with w hw hd'
  obtain ⟨t,ha⟩ := h.exists_actual hd'
  exact ⟨hd',t,ha,(hw t ha).1,fun u hu => (hw u hu).2.trans (hw t ha).2.symm⟩

theorem endpoint (h : Range N α) (hd : v ∈ D N α) (hc : IsCompactOperator T)
    (hg : v ∉ good N α T) :
    (∃ s d : Y, actual N α v s ∧ ¬iso T v s ∧ d ≠ 0 ∧ eqB T v s d 0) ∨
    (∃ s t : Y, actual N α v s ∧ actual N α v t ∧ s ≠ t ∧
      en α v (phys N α v s) = en α v (phys N α v t)) := by
  obtain ⟨s,hs⟩ := h.exists_actual hd
  by_cases hi : iso T v s
  · have hn : ¬ ∀ t, actual N α v t → t = s := fun hu => hg ⟨hd,s,hs,hi,hu⟩
    push Not at hn
    obtain ⟨t,ht,he⟩ := hn
    exact Or.inr ⟨t,s,ht,hs,he,ht.energy_eq hs h⟩
  · obtain ⟨d,hne,hb⟩ := kernel_exists (h.valid hd) hs.shape hc hi
    exact Or.inl ⟨s,d,hs,hi,hne,hb⟩

end Control057
end
end
