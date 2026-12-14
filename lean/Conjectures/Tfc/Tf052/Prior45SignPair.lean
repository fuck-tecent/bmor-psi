import Conjectures.Tfc.Tf052.Prior45SignTop
noncomputable section
namespace TF45
open Spectral079.Gal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T : E →L[ℝ] E} {b c : ℝ}

lemma test_two (x y : E) (h : ∀ a b:ℝ, a≠0 ∨ b≠0 →
    (a • x + b • y)≠0 ∧ c*‖a • x + b • y‖^2 ≤ inner ℝ (a • x + b • y) (T (a • x + b • y))) :
    ∀ u:E, ∃ z:E, z≠0 ∧ inner ℝ u z=0 ∧ c*‖z‖^2 ≤ inner ℝ z (T z) := by
  intro u
  by_cases e : inner ℝ u x=0
  · have hx := h 1 0 (Or.inl one_ne_zero)
    simp only [one_smul,zero_smul,add_zero] at hx
    exact ⟨x,hx.1,e,hx.2⟩
  have hx := h (-inner ℝ u y) (inner ℝ u x) (Or.inr e)
  refine ⟨_,hx.1,?_,hx.2⟩
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  ring

theorem sandwich (hs : T.toLinearMap.IsSymmetric) (hc : IsCompactOperator T)
    (cp : 0<c) (test : ∀ u:E, ∃ x:E, x≠0 ∧ inner ℝ u x=0 ∧ c*‖x‖^2 ≤ inner ℝ x (T x))
    (low : ∃ u:E, ∀ x, inner ℝ u x=0 → inner ℝ x (T x) ≤ b*‖x‖^2)
    (top : ∃ x,b*‖x‖^2 < inner ℝ x (T x)) :
    ∃ l : ℝ, c≤l ∧ l≤b ∧ Negative (ContinuousLinearMap.id ℝ E-l⁻¹ • T) ∧
      ∃ x:E, T x=l • x ∧ x≠0 := by
  have pos (u:E) : ∃ x:E, inner ℝ u x=0 ∧ 0 < inner ℝ x (T x) := by
    obtain ⟨x,hx,e,h⟩ := test u
    exact ⟨x,e,(mul_pos cp (sq_pos_of_pos (norm_pos_iff.mpr hx))).trans_le h⟩
  obtain ⟨s,v,_,vn,_,vt,vm⟩ := maximize hs hc 0 (by simp) (pos 0)
  obtain ⟨z,hz⟩ := top
  have sb : b<s := lt_of_mul_lt_mul_right (hz.trans_le (vm z (inner_zero_left _))) (sq_nonneg _)
  have vd (x:E) : inner ℝ v (T x)=s*inner ℝ v x := by
    rw [←hs.apply_clm,vt,real_inner_smul_left]
  obtain ⟨l,w,lp,wn,vw,wt,wm⟩ := maximize hs hc v
    (fun x h => by rw [vd,h,mul_zero]) (pos v)
  obtain ⟨x,hx,ex,h⟩ := test v
  have cl := le_of_mul_le_mul_right (h.trans (wm _ ex)) (sq_pos_of_pos (norm_pos_iff.mpr hx))
  have lb : l≤b := by
    by_contra! bl
    obtain ⟨u,hu⟩ := low
    have m := lt_min sb bl
    have t (a b : ℝ) (ne : a≠0 ∨ b≠0) :
        a • v + b • w ≠ 0 ∧ min s l * ‖a • v + b • w‖^2 ≤
          inner ℝ (a • v + b • w) (T (a • v + b • w)) := by
      have n : ‖a • v + b • w‖^2=a^2+b^2 := by
        rw [norm_add_sq_real,norm_smul,norm_smul,vn,wn,mul_one,mul_one,real_inner_smul_left,
          real_inner_smul_right,vw,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]; ring
      constructor
      · intro eq
        rw [eq,norm_zero] at n
        rcases ne with e|e
        · nlinarith [sq_pos_of_ne_zero e]
        nlinarith [sq_pos_of_ne_zero e]
      rw [n,map_add,map_smul,map_smul,vt,wt,inner_add_left,inner_add_right,inner_add_right]
      simp only [real_inner_smul_left,real_inner_smul_right,vw,show inner ℝ w v = 0 by rw [real_inner_comm,vw],
        real_inner_self_eq_norm_sq,vn,wn]
      nlinarith only [mul_le_mul_of_nonneg_right (min_le_left s l) (sq_nonneg a),
        mul_le_mul_of_nonneg_right (min_le_right s l) (sq_nonneg b)]
    obtain ⟨y,hy,ey,hh⟩ := test_two v w t u
    exact m.not_ge (le_of_mul_le_mul_right (hh.trans (hu y ey)) (sq_pos_of_pos (norm_pos_iff.mpr hy)))
  have ls := lb.trans_lt sb
  refine ⟨l,cl,lb,⟨v,?_,?_⟩,w,wt,norm_ne_zero_iff.mp (by rw [wn];norm_num)⟩
  · change inner ℝ v (v - l⁻¹ • T v) < 0
    rw [inner_sub_right,real_inner_smul_right,vd,real_inner_self_eq_norm_sq,vn,one_pow,
      mul_one,inv_mul_eq_div,sub_neg]
    exact (one_lt_div lp).mpr ls
  intro y hy
  change inner ℝ v (y - l⁻¹ • T y)=0 at hy
  rw [inner_sub_right,real_inner_smul_right,vd,inv_mul_eq_div] at hy
  have hyy : inner ℝ v y=0 := by
    field_simp at hy
    exact (mul_eq_zero.mp (show (l-s)*inner ℝ v y=0 by linarith)).resolve_left (sub_ne_zero.mpr ls.ne)
  change 0 ≤ inner ℝ y (y-l⁻¹ • T y)
  rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,inv_mul_eq_div,sub_nonneg]
  exact (div_le_iff₀ lp).mpr ((wm y hyy).trans_eq (mul_comm _ _))
end TF45
