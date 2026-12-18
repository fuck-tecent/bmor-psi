import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.TestPrep

noncomputable section
namespace Shift18
open Set Metric TestPrep

private lemma strip_compact_aux (L : ℝ) (hL : 100 ≤ L) : IsCompact (D L) := by
  have ht : 0 < L := by linarith
  have hb : 2/L ≤ 2 := (div_le_iff₀ ht).mpr (by linarith)
  have hd : IsClosed (D L) :=
    (isClosed_le Complex.continuous_re.abs continuous_const).inter
      (isClosed_le Complex.continuous_im.abs continuous_const)
  refine (isCompact_closedBall (0:ℂ) 9).of_isClosed_subset hd ?_
  intro z hz
  rw [mem_closedBall, dist_zero_right]
  linarith [hz.1,hz.2,Complex.norm_le_abs_re_add_abs_im z]

private lemma weight_inside (L h : ℝ) (hL : 100 ≤ L) (hh : |h| ≤ 1/2)
    (z : ℂ) (hz : w L h z ≠ 0) : closedBall z (1/L) ⊆ D L := by
  have ht : 0 < L := by linarith
  have hb : 1/L ≤ 1/2 := (div_le_iff₀ ht).mpr (by linarith)
  have h₂ : 1/L + 1/L = 2/L := by ring
  have hw := (Mesh12.weight a (-h) L a_pos ht).2.1 z
  have h₁ : |z.re - -h| ≤ a := le_of_not_gt (fun h => hz (hw (Or.inl h)))
  have h₀ : |z.im| ≤ 1/L := le_of_not_gt (fun h => hz (hw (Or.inr h)))
  intro r hr
  rw [mem_closedBall, dist_eq_norm] at hr
  have hr' := (Complex.abs_re_le_norm (r-z)).trans hr
  have hi' := (Complex.abs_im_le_norm (r-z)).trans hr
  rw [Complex.sub_re] at hr'
  rw [Complex.sub_im] at hi'
  obtain ⟨h₃,h₄⟩ := abs_le.mp hr'
  obtain ⟨h₅,h₆⟩ := abs_le.mp hi'
  obtain ⟨h₇,h₈⟩ := abs_le.mp h₁
  obtain ⟨h₉,h₁₀⟩ := abs_le.mp h₀
  obtain ⟨h₁₁,h₁₂⟩ := abs_le.mp hh
  exact ⟨abs_le.mpr ⟨by linarith [a_bounds.2], by linarith [a_bounds.2]⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩⟩

theorem test_scaled : ∃ C : ℝ, 0 < C ∧ ∀ L h : ℝ, 100 ≤ L → |h| ≤ 1/2 →
    IsCompact (D L) ∧ Mesh12.Jensen.Test (D L) (w L h) ∧
    (∀ z u : ℂ, ‖u‖ ≤ 1 →
      ‖w L h (z+u) + w L h (z-u) - 2*w L h z‖ ≤ C * L^2 * ‖u‖^2) ∧
    (∀ z u : ℂ, ‖u‖ ≤ 1 →
      ‖(w L h-w L 0) (z+u)+(w L h-w L 0) (z-u)-2*(w L h-w L 0) z‖ ≤
        C * (L+L^2*|h|) * ‖u‖^2) := by
  obtain ⟨A,B,C,hh⟩ := horizontal_bounded
  obtain ⟨P,Q,R,hv⟩ := vertical_bounded
  have hA := hh.nzA
  have hB := hh.nzB
  have hC := hh.nzC
  have hP := hv.nzA
  have hQ := hv.nzB
  have hR := hv.nzC
  let K := 1 + 2*C*P + (A+B)*R + 4*B*Q
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K,hK,?_⟩
  intro L h hL hp
  have ht : 0 < L := by linarith
  have ho : 1 ≤ L := by linarith
  have hs := weight_inside L h hL hp
  have hd := strip_compact_aux L hL
  have hc : Continuous (w L h) := (Mesh12.weight a (-h) L a_pos ht).1
  have hss : HasCompactSupport (w L h) :=
    HasCompactSupport.of_support_subset_isCompact hd
      (fun z hz => hs z hz (mem_closedBall_self (by positivity)))
  have hg := comp_bnd hv (0:ℂ) L ht.le (fun z => (L:ℂ)*z) (by simp [mul_add])
    (by simp [mul_sub]) (fun u => by simp [Real.norm_eq_abs,abs_of_pos ht])
  simp only [zero_add] at hg
  have hf := comp_bnd hh (h:ℂ) 1 zero_le_one (fun z => z) (by simp) (by simp) (by simp)
  simp only [one_pow,mul_one] at hf
  have hac : C*P + A*(R*L^2) + 2*B*(Q*L) ≤ K*L^2 := by
    have h₀ : C*P + A*R + 2*B*Q ≤ K := by
      unfold K
      linarith [mul_nonneg hC hP, mul_nonneg hB hR, mul_nonneg hB hQ]
    linarith only [mul_le_mul_of_nonneg_right h₀ (sq_nonneg L),
      le_mul_of_one_le_right (by positivity : 0 ≤ C*P) (one_le_pow₀ ho (n:=2)),
      le_mul_of_one_le_right (by positivity : 0 ≤ B*Q*L) ho]
  have hdc : 2*C*P + B*|h| *(R*L^2) + 2*(2*B)*(Q*L) ≤ K*(L+L^2*|h|) := by
    have h₀ : 2*C*P + 4*B*Q ≤ K := by
      unfold K
      linarith [mul_nonneg (add_nonneg hA hB) hR]
    have h₁ : B*R ≤ K := by
      unfold K
      linarith [mul_nonneg hA hR, mul_nonneg hC hP, mul_nonneg hB hQ]
    linarith only [mul_le_mul_of_nonneg_right h₀ ht.le,
      mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ L^2*|h|),
      le_mul_of_one_le_right (by positivity : 0 ≤ C*P) ho]
  have hcen (z u : ℂ) (_hu : ‖u‖ ≤ 1) :
      ‖w L h (z+u) + w L h (z-u) - 2*w L h z‖ ≤ K * L^2 * ‖u‖^2 := by
    rw [factor, factor, factor]
    exact ((mul_bnd hf hg).cen z u).trans (mul_le_mul_of_nonneg_right hac (sq_nonneg _))
  refine ⟨hd,⟨hc,hss,⟨1/L,by positivity,hs⟩,⟨K*L^2,by positivity,hcen⟩⟩,hcen,?_⟩
  have he (z : ℂ) : (w L h-w L 0) z =
      (horizontal ((h:ℂ)+z) - horizontal z) * vertical ((L:ℂ)*z) := by
    rw [Pi.sub_apply,factor,factor,Complex.ofReal_zero,zero_add,sub_mul]
  intro z u _
  rw [he,he,he]
  exact ((mul_bnd (difference_bnd hh h) hg).cen z u).trans
    (mul_le_mul_of_nonneg_right hdc (sq_nonneg _))

end Shift18
