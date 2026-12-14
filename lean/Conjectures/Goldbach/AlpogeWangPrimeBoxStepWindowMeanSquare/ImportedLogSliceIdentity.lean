import Mathlib

-- SPDX-License-Identifier: Apache-2.0
-- Upstream source: AlpogeWangPrimeBoxLogSliceIdentity
-- Goldbach-Proofs main commit bcacc5f9868891ec90ac457634532d766c5efcf8; author stardustlc666.
-- Original source SHA256 e525969cdb059baf92ff0dd18acfeb43a76e7cd5c13feb6bcb7e0bbd6bdb44ba.
-- Adapted with task-local names.
open MeasureTheory Set Finset
namespace StepWindowOwnedWangLogSlice
noncomputable section
private def coord {n:ℕ} (e:ℝ) (z:Fin n→ℝ) (i:Fin n) := Real.exp (e*z i)
private def jac {n:ℕ} (e:ℝ) (z:Fin n→ℝ) : (Fin n→ℝ) →L[ℝ] (Fin n→ℝ) :=
  ContinuousLinearMap.pi fun i => (ContinuousLinearMap.toSpanSingleton ℝ (e*coord e z i)).comp (ContinuousLinearMap.proj i)
private lemma change {n:ℕ} {e:ℝ} (he:0 < e) (s:Set (Fin n→ℝ)) (hs:MeasurableSet s) (f:(Fin n→ℝ)→ℝ) :
    (∫ p in coord e '' s,f p) = ∫ z in s,(∏ i,e*coord e z i)*f (coord e z) := by
  have df (z:Fin n→ℝ) : HasFDerivAt (coord e) (jac e z) z := by
    rw [jac,hasFDerivAt_pi]
    intro i
    have d : HasDerivAt (fun x:ℝ => Real.exp (e*x)) (e*coord e z i) (z i) := by
      simpa only [coord,id,mul_one,mul_comm] using ((hasDerivAt_id (z i)).const_mul e).exp
    have hc := d.hasFDerivAt.comp z (hasFDerivAt_apply (𝕜:=ℝ) i z)
    exact hc
  have hij : Function.Injective (coord (n:=n) e) := by
    intro z v h
    exact funext fun i => mul_left_cancel₀ he.ne' (Real.exp_injective (congrFun h i))
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs (fun z _ => (df z).hasFDerivWithinAt) hij.injOn]
  apply setIntegral_congr_fun hs
  intro z _
  change |(jac e z).det| * f (coord e z) = _
  simp only [jac,ContinuousLinearMap.det_pi,ContinuousLinearMap.det_toSpanSingleton]
  rw [abs_of_nonneg (show 0 ≤ ∏ i,e*coord e z i from prod_nonneg fun i _ => mul_nonneg he.le (Real.exp_pos _).le)]
private def cut (J:Set ℝ) (e s:ℝ) : ℝ := J.indicator id (Real.exp (e*s))
private def den (I:Set ℝ) := I.indicator (fun x:ℝ => x⁻¹)
private lemma prod_coord {n:ℕ} (e:ℝ) (z:Fin n→ℝ) : (∏ i,coord e z i) = Real.exp (e*∑ i,z i) := by
  rw [mul_sum,Real.exp_sum]; rfl
private lemma straighten {n:ℕ} {e:ℝ} (he:0 < e) {J:Set ℝ} (hJ:MeasurableSet J)
    (I:Fin n→Set ℝ) (hI:∀ i,MeasurableSet (I i)) :
    let dom := {p:Fin n→ℝ | (∀ i,0 < p i ∧ Real.log (p i)/e ∈ I i) ∧ (∏ i,p i) ∈ J}
    (∫ p in dom, ∏ i,(Real.log (p i))⁻¹) =
    ∫ z:Fin n→ℝ,cut J e (∑ i,z i)*∏ i,den (I i) (z i) := by
  classical
  intro dom
  let s := (univ.pi I) ∩ ((fun z:Fin n→ℝ => Real.exp (e*∑ i,z i)) ⁻¹' J)
  have hs : MeasurableSet s := (MeasurableSet.univ_pi hI).inter (hJ.preimage (by fun_prop))
  have image : coord e '' s = dom := by
    ext p
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨fun i => ⟨Real.exp_pos _,?_⟩,?_⟩
      · simpa [coord,he.ne'] using (mem_univ_pi.mp hz.1 i)
      · rw [prod_coord]; exact hz.2
    · rintro ⟨hp,hv⟩
      let z := fun i => Real.log (p i)/e
      have hc : coord e z = p := funext fun i => by dsimp only [coord,z]; rw [show e*(Real.log (p i)/e)=Real.log (p i) by field_simp,Real.exp_log (hp i).1]
      refine ⟨z,⟨mem_univ_pi.mpr (fun i => (hp i).2),?_⟩,hc⟩
      change Real.exp (e*∑ i,z i) ∈ J
      rwa [←prod_coord,hc]
  rw [←image,change he s hs,←integral_indicator hs]
  apply integral_congr_ae
  filter_upwards with z
  by_cases h:z ∈ s
  · rw [indicator_of_mem h]
    have hbox := mem_univ_pi.mp h.1
    have ht : Real.exp (e*∑ i,z i) ∈ J := h.2
    dsimp only [cut]
    rw [indicator_of_mem ht,id_eq,←prod_coord,←prod_mul_distrib,←prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    rw [den,indicator_of_mem (hbox i)]
    simp only [coord,Real.log_exp,mul_inv_rev]
    ring_nf
    field_simp [he.ne']
  · rw [indicator_of_notMem h]
    by_cases ht:Real.exp (e*∑ i,z i) ∈ J
    · have hn : ¬∀ i,z i ∈ I i := fun ha => h ⟨mem_univ_pi.mpr ha,ht⟩
      obtain ⟨i,hi⟩ := not_forall.mp hn
      rw [prod_eq_zero (mem_univ i) (show den (I i) (z i)=0 from indicator_of_notMem hi _),mul_zero]
    · simp only [cut,indicator_of_notMem ht,zero_mul]
private lemma oneCoord {e:ℝ} (he:0<e) {J:Set ℝ} (hJ:MeasurableSet J) (hj:J ⊆ Ioi 0)
    (c:ℝ) (a:ℝ→ℝ) :
    (∫ y in J,a (Real.log y/e-c)) = e*(∫ t:ℝ,cut J e (t+c)*a t) := by
  let Y := fun t:ℝ => Real.exp (e*(t+c))
  let s := Y ⁻¹' J
  have hs : MeasurableSet s := hJ.preimage (by dsimp only [Y]; fun_prop)
  have eq : Y '' s = J := by
    ext y
    constructor
    · rintro ⟨t,ht,rfl⟩; exact ht
    · intro hy
      have ex : Y (Real.log y/e-c)=y := by dsimp only [Y]; rw [sub_add_cancel,show e*(Real.log y/e)=Real.log y by field_simp,Real.exp_log (hj hy)]
      exact ⟨_,show Y (Real.log y/e-c) ∈ J by rwa [ex],ex⟩
  have inj : Function.Injective Y := fun _ _ hh => add_right_cancel (mul_left_cancel₀ he.ne' (Real.exp_injective hh))
  have der (x:ℝ) : HasDerivAt Y (e*Y x) x := by
    simpa only [Y,id,mul_one,mul_comm] using (((hasDerivAt_id x).add_const c).const_mul e).exp
  conv_lhs => rw [←eq]
  rw [integral_image_eq_integral_abs_deriv_smul hs (fun x _ => (der x).hasDerivWithinAt) inj.injOn,←integral_const_mul,←integral_indicator hs]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht:Y t ∈ J
  · rw [indicator_of_mem (show t ∈ s from ht)]
    change |e*Y t| * (a (Real.log (Y t)/e-c)) = e*(J.indicator id (Y t)*a t)
    rw [indicator_of_mem ht,abs_of_pos (mul_pos he (Real.exp_pos _))]
    simp [Y,he.ne',mul_assoc]
  · rw [indicator_of_notMem (show t ∉ s from ht)]
    change 0 = e*(J.indicator id (Y t)*a t)
    rw [indicator_of_notMem ht,zero_mul,mul_zero]
end
end StepWindowOwnedWangLogSlice
open StepWindowOwnedWangLogSlice
theorem Conjectures.Goldbach.StepWindowOwnedLogSliceIdentity : (by
  classical
  exact
    ∀ (k : ℕ) (lo hi X Y₁ Y₂ : ℝ) (I : Fin (k+1) → Set ℝ),
      0 < lo → lo < hi → 1 < X → 0 < Y₁ → Y₁ ≤ Y₂ →
      (∀ i, MeasurableSet (I i) ∧ I i ⊆ Set.Icc lo hi) →
      let ell := Real.log X
      let a := fun i x => if x ∈ I i then x⁻¹ else 0
      let domain := {p : Fin (k+1) → ℝ |
        (∀ i, 0 < p i ∧ Real.log (p i)/ell ∈ I i) ∧
        (∏ i, p i) ∈ Set.Ioc Y₁ Y₂}
      let G := fun s : ℝ =>
        ∫ z : (Fin k → ℝ), a (Fin.last k) (s-∑ i, z i) * ∏ i : Fin k, a i.castSucc (z i)
      ell * (∫ p in domain, ∏ i, (Real.log (p i))⁻¹) =
        ∫ y in Set.Ioc Y₁ Y₂, G (Real.log y/ell)) := by
  classical
  intro k lo hi X Y₁ Y₂ I hlo hlu hX hY hYY hI ell a dom G
  let J := Ioc Y₁ Y₂
  have em : 0 < ell := Real.log_pos hX
  have jy : J ⊆ Ioi 0 := fun _ hy => hY.trans hy.1
  have adef (i:Fin (k+1)) : a i = den (I i) := by ext x; rw [den,indicator_apply]
  have am (i:Fin (k+1)) : Measurable (a i) := by rw [adef,den]; exact measurable_id.inv.indicator (hI i).1
  have an (i:Fin (k+1)) (x:ℝ) : 0 ≤ a i x := by
    rw [adef]; exact indicator_nonneg (fun y hy => inv_nonneg.mpr (hlo.trans_le ((hI i).2 hy).1).le) _
  have au (i:Fin (k+1)) (x:ℝ) : a i x ≤ lo⁻¹ := by
    rw [adef,den]; by_cases hx:x ∈ I i
    · rw [indicator_of_mem hx]; exact inv_anti₀ hlo ((hI i).2 hx).1
    · rw [indicator_of_notMem hx]; positivity
  have ai (i:Fin (k+1)) : Integrable (a i) := by
    rw [adef,den,integrable_indicator_iff (hI i).1]
    exact ((continuousOn_id : ContinuousOn id (Icc lo hi)).inv₀ (fun x hx => (hlo.trans_le hx.1).ne')).integrableOn_Icc.mono_set (hI i).2
  let last := Fin.last k
  let p := fun z:Fin k→ℝ => ∏ i:Fin k,a i.castSucc (z i)
  have ip : Integrable p := Integrable.fintype_prod (fun i:Fin k => ai i.castSucc)
  have mp : Measurable p := Finset.measurable_prod _ (fun i _ => (am i.castSucc).comp (measurable_pi_apply i))
  have np (z:Fin k→ℝ) : 0 ≤ p z := prod_nonneg fun i _ => an _ _
  let W := cut J ell
  have wm : Measurable W := ((measurable_id.indicator measurableSet_Ioc).comp (by fun_prop : Measurable (fun s:ℝ => Real.exp (ell*s))))
  have wn (s:ℝ) : 0 ≤ W s := indicator_nonneg (fun y (hy:y ∈ J) => (jy hy).le) _
  have wu (s:ℝ) : W s ≤ Y₂ := by
    dsimp only [W,cut]; by_cases h:Real.exp (ell*s) ∈ J
    · rw [indicator_of_mem h]; exact h.2
    · rw [indicator_of_notMem h]; linarith
  let g := fun v:ℝ × (Fin k→ℝ) => W (v.1+∑ i,v.2 i)*(a last v.1*p v.2)
  have ig : Integrable g (volume.prod volume) := by
    apply (((ai last).mul_prod ip).const_mul Y₂).mono'
    · apply Measurable.aestronglyMeasurable; dsimp only [g]; fun_prop
    · filter_upwards with v
      change ‖W _*(a last v.1*p v.2)‖ ≤ _
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (wn _) (mul_nonneg (an ..) (np _)))]
      exact mul_le_mul_of_nonneg_right (wu _) (mul_nonneg (an ..) (np _))
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) last
  have ep : MeasurePreserving e := volume_preserving_piFinSuccAbove _ _
  have raw := straighten em (J:=J) measurableSet_Ioc I (fun i => (hI i).1)
  change (∫ v in dom,∏ i,(Real.log (v i))⁻¹) = _ at raw
  have split : (∫ v in dom,∏ i,(Real.log (v i))⁻¹) = ∫ z, ∫ t:ℝ,g (t,z) := calc
    _ = ∫ v:Fin (k+1)→ℝ,g (e v) := by
      rw [raw]; apply integral_congr_ae; filter_upwards with v
      change cut J ell (∑ i,v i)*(∏ i,den (I i) (v i)) =
        W (v last+∑ i:Fin k,v (last.succAbove i))*(a last (v last)*∏ i:Fin k,a i.castSucc (v (last.succAbove i)))
      simp_rw [←adef]
      rw [Fin.sum_univ_castSucc,Fin.prod_univ_castSucc]
      simp only [last,Fin.succAbove_last,W]
      ring
    _ = ∫ v,g v := ep.integral_comp' g
    _ = _ := integral_prod_symm g ig
  let q := fun v:ℝ × (Fin k→ℝ) => a last (Real.log v.1/ell-∑ i,v.2 i)*p v.2
  have iq : Integrable q ((volume.restrict J).prod volume) := by
    have ic : Integrable (fun _:ℝ => lo⁻¹) (volume.restrict J) := integrableOn_const (by simp [J,Real.volume_Ioc])
    apply (ic.mul_prod ip).mono'
    · apply Measurable.aestronglyMeasurable; dsimp only [q]; fun_prop
    · filter_upwards with v
      change ‖a last _*p v.2‖ ≤ _
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (an ..) (np _))]
      exact mul_le_mul_of_nonneg_right (au ..) (np _)
  rw [split,←integral_const_mul]
  change (∫ z:Fin k→ℝ,ell*∫ t:ℝ,g (t,z)) = ∫ y in J,∫ z:Fin k→ℝ,q (y,z)
  rw [integral_integral_swap (f:=fun y z => q (y,z)) iq]
  apply integral_congr_ae
  filter_upwards with z
  have eq := oneCoord em (J:=J) measurableSet_Ioc jy (∑ i,z i) (a last)
  change (ell*(∫ t:ℝ,W (t+∑ i,z i)*(a last t*p z))) =
    ∫ y in J,a last (Real.log y/ell-∑ i,z i)*p z
  simp_rw [←mul_assoc,integral_mul_const]
  rw [eq]
  ring
