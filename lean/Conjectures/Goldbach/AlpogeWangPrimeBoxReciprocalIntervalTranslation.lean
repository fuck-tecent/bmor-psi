import Mathlib
open MeasureTheory Set

theorem Conjectures.Goldbach.AlpogeWangPrimeBoxReciprocalIntervalTranslation : (by
  classical
  exact
    ∀ (l u h : ℝ), 0 < l → l ≤ u →
      let a := fun x : ℝ => if x ∈ Set.Ico l u then x⁻¹ else 0
      MeasureTheory.Integrable (fun x : ℝ => |a (x+h)-a x|) ∧
      (∫ x : ℝ, |a (x+h)-a x|) ≤ 2*|h|/l) := by
  classical
  intro l u h hl hu a
  have hf : Integrable a := by
    have eq : a = (Ico l u).indicator (fun x:ℝ => x⁻¹) := funext fun x => by rw [indicator_apply]
    rw [eq]
    apply (integrable_indicator_iff measurableSet_Ico).mpr
    apply IntegrableOn.mono_set _ Ico_subset_Icc_self
    exact ((continuousOn_id : ContinuousOn id (Icc l u)).inv₀ (fun x hx => (hl.trans_le hx.1).ne')).integrableOn_Icc
  have shifted (t:ℝ) : Integrable (fun x => a (x+t)) := hf.comp_add_right t
  have hi (t:ℝ) : Integrable (fun x => |a (x+t)-a x|) := ((shifted t).sub hf).abs
  refine ⟨hi h,?_⟩
  have pos (t:ℝ) (ht:0 ≤ t) : (∫ x:ℝ, |a (x+t)-a x|) ≤ 2*t/l := by
    let s := Ico (l-t) l
    let b := s.indicator (fun _ : ℝ => 2/l)
    have ib : Integrable b := (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const (by simp [s,Real.volume_Ico]))
    have bn (x:ℝ) : 0 ≤ b x := indicator_nonneg (fun _ _ => by positivity) _
    have an (x:ℝ) : 0 ≤ a x := by
      dsimp only [a]
      split_ifs with hx
      · exact inv_nonneg.mpr (hl.trans_le hx.1).le
      · rfl
    have bd (x:ℝ) : 2*(a (x+t)-a x) ≤ b x := by
      by_cases hy:x+t ∈ Ico l u
      · rw [show a (x+t) = (x+t)⁻¹ by dsimp only [a]; rw [if_pos hy]]
        by_cases hx:l ≤ x
        · have hxu : x < u := by linarith [hy.2]
          rw [show a x=x⁻¹ by dsimp only [a]; rw [if_pos (show x ∈ Ico l u from ⟨hx,hxu⟩)]]
          have e := inv_anti₀ (hl.trans_le hx) (show x ≤ x+t by linarith)
          linarith [bn x]
        · have inS : x ∈ s := ⟨by linarith [hy.1],lt_of_not_ge hx⟩
          rw [show b x=2/l from indicator_of_mem inS _]
          have e := inv_anti₀ hl hy.1
          rw [div_eq_mul_inv]
          linarith [an x]
      · rw [show a (x+t)=0 by dsimp only [a]; rw [if_neg hy]]
        linarith [bn x,an x]
    have step (x:ℝ) : |a (x+t)-a x| ≤ a x-a (x+t)+b x :=
      abs_le.mpr ⟨by linarith [bn x],by linarith [bd x]⟩
    have eqb : (∫ x:ℝ,b x)=t*(2/l) := by
      rw [show (∫ x:ℝ,b x) = volume.real s • (2/l) from integral_indicator_const _ measurableSet_Ico]
      simp only [s,Real.volume_real_Ico,smul_eq_mul]
      rw [show l-(l-t)=t by ring,max_eq_left ht]
    calc
      _ ≤ ∫ x:ℝ, a x-a (x+t)+b x := integral_mono (hi t) ((hf.sub (shifted t)).add ib) step
      _ = (∫ x:ℝ,a x-a (x+t)) + ∫ x:ℝ,b x := integral_add (hf.sub (shifted t)) ib
      _ = _ := by rw [integral_sub hf (shifted t),integral_add_right_eq_self,eqb]; ring
  by_cases hh:0 ≤ h
  · simpa only [abs_of_nonneg hh] using pos h hh
  · have hp := pos (-h) (by linarith)
    rw [abs_of_neg (lt_of_not_ge hh)]
    refine le_trans (le_of_eq ?_) hp
    calc
      _ = ∫ x:ℝ, (fun y:ℝ => |a (y+-h)-a y|) (x+h) := by
        apply integral_congr_ae
        filter_upwards with x
        simp only [add_neg_cancel_right]
        exact abs_sub_comm ..
      _ = _ := integral_add_right_eq_self (fun y:ℝ => |a (y+-h)-a y|) h