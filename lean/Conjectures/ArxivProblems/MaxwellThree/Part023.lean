import Conjectures.ArxivProblems.MaxwellThree.Part022

section

open Set

namespace MaxwellCausticExtremum.Arc

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem two_stationary {a b : ℝ} (hab : a < b) (f g speed slope : ℝ → ℝ)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (df : ∀ t ∈ Ioo a b, HasDerivAt f (speed t) t)
    (dg : ∀ t ∈ Ioo a b, HasDerivAt g (slope t * speed t) t)
    (hs : InjOn slope (Ioo a b)) (ef : f a = f b) (eg : g a = g b) :
    ∃ t ∈ Ioo a b, ∃ u ∈ Ioo a b, t ≠ u ∧ speed t = 0 ∧ speed u = 0 := by
  obtain ⟨m,hm,em⟩ := exists_hasDerivAt_eq_zero hab hf ef df
  have left : Ioo a m ⊆ Ioo a b := fun _ ht => ⟨ht.1,ht.2.trans hm.2⟩
  have right : Ioo m b ⊆ Ioo a b := fun _ ht => ⟨hm.1.trans ht.1,ht.2⟩
  have lc : Icc a m ⊆ Icc a b := fun _ ht => ⟨ht.1,ht.2.trans hm.2.le⟩
  have rc : Icc m b ⊆ Icc a b := fun _ ht => ⟨hm.1.le.trans ht.1,ht.2⟩
  by_cases he : f a = f m
  · obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_zero hm.1 (hf.mono lc) he
      (fun t ht => df t (left ht))
    exact ⟨t,left ht,m,hm,ht.2.ne,e,em⟩
  obtain ⟨t,ht,et⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f speed hm.1 (hf.mono lc)
    (fun t ht => df t (left ht)) g (fun t => slope t*speed t) (hg.mono lc)
    (fun t ht => dg t (left ht))
  obtain ⟨u,hu,eu⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f speed hm.2 (hf.mono rc)
    (fun t ht => df t (right ht)) g (fun t => slope t*speed t) (hg.mono rc)
    (fun t ht => dg t (right ht))
  by_cases hst : speed t = 0
  · exact ⟨t,left ht,m,hm,ht.2.ne,hst,em⟩
  by_cases hsu : speed u = 0
  · exact ⟨m,hm,u,right hu,hu.1.ne,em,hsu⟩
  rw [← ef, ← eg] at eu
  rw [← mul_assoc] at et eu
  have et' := mul_right_cancel₀ hst et
  have eu' := mul_right_cancel₀ hsu eu
  have same : (f m-f a)*slope t = (f m-f a)*slope u := by linarith
  exact (ht.2.trans hu.1).ne.elim
    (hs (left ht) (right hu) (mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm he)) same))

 


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem injective_of_three_stationary
    (F V : ℝ → ℝ × ℝ) (p : ℝ) (period : Function.Periodic F p)
    (diff : ∀ t, HasDerivAt F (V t) t)
    (count : ∀ a, {t ∈ Ioo a (a+p) | V t = 0}.encard ≤ 3)
    (charts : ∀ a b : ℝ, a < b → b < a+p →
      ∃ (L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) (s m : ℝ → ℝ), InjOn m (Ioo a b) ∧
        ∀ t ∈ Ioo a b, L (V t) = (s t,m t*s t)) :
    ∀ a, InjOn F (Ico a (a+p)) := by
  have arc {a b : ℝ} (hab : a < b) (hbp : b < a+p) (he : F a = F b) :
      ∃ t ∈ Ioo a b, ∃ u ∈ Ioo a b, t ≠ u ∧ V t = 0 ∧ V u = 0 := by
    obtain ⟨L,s,m,hm,hL⟩ := charts a b hab hbp
    let f (t : ℝ) := (L (F t)).1
    let g (t : ℝ) := (L (F t)).2
    have d (t : ℝ) := L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (diff t)
    have df (t : ℝ) : HasDerivAt f (L (V t)).1 t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (d t)
    have dg (t : ℝ) : HasDerivAt g (L (V t)).2 t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (d t)
    obtain ⟨t,ht,u,hu,hne,zt,zu⟩ := two_stationary hab f g s m
      (fun t _ => (df t).continuousAt.continuousWithinAt)
      (fun t _ => (dg t).continuousAt.continuousWithinAt)
      (fun t ht => by simpa only [hL t ht] using df t)
      (fun t ht => by simpa only [hL t ht] using dg t)
      hm (congrArg (fun z => (L z).1) he) (congrArg (fun z => (L z).2) he)
    have zero (t : ℝ) (ht : t ∈ Ioo a b) (hz : s t = 0) : V t = 0 := by
      apply L.injective
      rw [hL t ht,hz,mul_zero,map_zero]
      rfl
    exact ⟨t,ht,u,hu,hne,zero t ht zt,zero u hu zu⟩
  have noReturn (a b : ℝ) (hab : a < b) (hbp : b < a+p) (he : F a = F b) : False := by
    obtain ⟨t,ht,u,hu,htu,zt,zu⟩ := arc hab hbp he
    obtain ⟨v,hv,w,hw,hvw,zv,zw⟩ := arc hbp (by linarith) (he.symm.trans (period a).symm)
    let S : Set ℝ := {t,u,v,w}
    have four : S.encard = 4 := Set.encard_eq_four.mpr
      ⟨t,u,v,w,htu,(ht.2.trans hv.1).ne,(ht.2.trans hw.1).ne,
        (hu.2.trans hv.1).ne,(hu.2.trans hw.1).ne,hvw,rfl⟩
    have sub : S ⊆ {z ∈ Ioo a (a+p) | V z = 0} := by
      rintro z (rfl|rfl|rfl|rfl)
      · exact ⟨⟨ht.1,ht.2.trans hbp⟩,zt⟩
      · exact ⟨⟨hu.1,hu.2.trans hbp⟩,zu⟩
      · exact ⟨⟨hab.trans hv.1,hv.2⟩,zv⟩
      · exact ⟨⟨hab.trans hw.1,hw.2⟩,zw⟩
    have bound := (Set.encard_le_encard sub).trans (count a)
    rw [four] at bound
    norm_num at bound
  intro a x hx y hy he
  rcases lt_trichotomy x y with h|h|h
  · exact (noReturn x y h (by linarith [hx.1,hy.2]) he).elim
  · exact h
  · exact (noReturn y x h (by linarith [hy.1,hx.2]) he.symm).elim

end MaxwellCausticExtremum.Arc

namespace MaxwellCausticExtremum.Arc

open Real

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
noncomputable def turnFrame (c : ℝ) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
  { toFun := fun p => (cos c*p.1+sin c*p.2,cos c*p.2-sin c*p.1)
    invFun := fun p => (cos c*p.1-sin c*p.2,cos c*p.2+sin c*p.1)
    left_inv := by
      rintro ⟨x,y⟩
      apply Prod.ext <;> dsimp
      · linear_combination x * sin_sq_add_cos_sq c
      · linear_combination y * sin_sq_add_cos_sq c
    right_inv := by
      rintro ⟨x,y⟩
      apply Prod.ext <;> dsimp
      · linear_combination x * sin_sq_add_cos_sq c
      · linear_combination y * sin_sq_add_cos_sq c
    map_add' := by intro x y; apply Prod.ext <;> dsimp <;> ring
    map_smul' := by intro a x; apply Prod.ext <;> dsimp <;> ring }

 

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem injective_in_angle_parameter (F V : ℝ → ℝ × ℝ) (period : Function.Periodic F π)
    (diff : ∀ t, HasDerivAt F (V t) t)
    (count : ∀ a, {t ∈ Ioo a (a+π) | V t = 0}.encard ≤ 3)
    (direction : ∀ t, ∃ k : ℝ, V t = (k*cos t,k*sin t)) :
    ∀ a, InjOn F (Ico a (a+π)) := by
  apply injective_of_three_stationary F V π period diff count
  intro a b _ hb
  let c := (a+b)/2
  have arc {t : ℝ} (ht : t ∈ Ioo a b) : t-c ∈ Ioo (-(π/2)) (π/2) := by
    dsimp [c]
    constructor <;> linarith [ht.1,ht.2]
  refine ⟨turnFrame c,fun t => (turnFrame c (V t)).1,fun t => tan (t-c),?_,?_⟩
  · intro x hx y hy he
    linarith only [strictMonoOn_tan.injOn (arc hx) (arc hy) he]
  · intro t ht
    obtain ⟨k,hk⟩ := direction t
    dsimp only
    rw [hk]
    apply Prod.ext
    · rfl
    · change cos c*(k*sin t)-sin c*(k*cos t) =
        tan (t-c)*(cos c*(k*cos t)+sin c*(k*sin t))
      have hc := (cos_pos_of_mem_Ioo (arc ht)).ne'
      rw [show cos c*(k*cos t)+sin c*(k*sin t) = k*cos (t-c) by
        rw [cos_sub]; ring,tan_eq_sin_div_cos]
      field_simp [hc]
      rw [sin_sub]
      ring

end MaxwellCausticExtremum.Arc

end
