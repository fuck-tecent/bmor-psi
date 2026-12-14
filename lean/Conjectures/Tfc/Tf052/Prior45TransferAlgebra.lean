import Conjectures.Tfc.Tf052.Prior45Sign
noncomputable section
namespace TF45
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T : E →L[ℝ] E}

theorem overlap {a ε δ l : ℝ} {u x y : E} (ha : 0<a) (_ep : 0<ε) (de : ε<δ/8)
    (hs : T.toLinearMap.IsSymmetric) (he : T x=l • x) (cl : 1-a*ε ≤ l) (lb : l ≤ 1+a*ε)
    (uy : inner ℝ u y=1) (hy : ‖y‖^2≤2)
    (low : ∀ z, inner ℝ u z=0 → inner ℝ z (T z) ≤ (1+a*ε)*‖z‖^2)
    (top : (1+a*ε)*‖y‖^2+a*δ ≤ inner ℝ y (T y)) :
    δ*(inner ℝ u x)^2 ≤ 8*ε*‖x‖^2 := by
  let t := inner ℝ u x
  let b := 1+a*ε
  have z : inner ℝ u (x-t • y)=0 := by
    rw [inner_sub_right,real_inner_smul_right,uy,mul_one]
    exact sub_self _
  have neg := low _ z
  have eq : inner ℝ x (T y)=l*inner ℝ x y := by rw [←hs.apply_clm,he,real_inner_smul_left]
  have e : inner ℝ y x=inner ℝ x y := real_inner_comm _ _
  rw [map_sub,map_smul,he,inner_sub_left,inner_sub_right,inner_sub_right,norm_sub_sq_real] at neg
  simp only [real_inner_smul_left,real_inner_smul_right,eq,e,real_inner_self_eq_norm_sq,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at neg
  have one : a*δ*t^2 ≤ (b-l)*(‖x‖^2-2*t*inner ℝ x y) := by
    unfold b
    linear_combination neg + t^2*top
  have two : ‖x‖^2-2*t*inner ℝ x y ≤ 2*‖x‖^2+2*t^2 := by
    have h := sq_nonneg ‖x + t • y‖
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at h
    nlinarith only [h,mul_le_mul_of_nonneg_left hy (sq_nonneg t)]
  have three := one.trans ((mul_le_mul_of_nonneg_left two (show 0≤b-l from sub_nonneg.mpr lb)).trans
    (mul_le_mul_of_nonneg_right (show b-l≤2*a*ε by unfold b;linarith) (by positivity)))
  apply le_of_mul_le_mul_left _ ha
  change a*(δ*t^2) ≤ _
  have dd : 8*ε≤δ := by linarith
  linear_combination 2*three + (a*t^2)*dd

lemma lift_lower {u:E} {b:ℝ} (low : ∀ x : E, inner ℝ u x=0 → x≠0 →
    ∃ c:ℝ,0<c ∧ inner ℝ (c • x) (T (c • x)) ≤ b*‖c • x‖^2) :
    ∀ x, inner ℝ u x=0 → inner ℝ x (T x) ≤ b*‖x‖^2 := by
  intro x hx
  by_cases e:x=0
  · simp [e]
  obtain ⟨c,hc,hh⟩ := low x hx e
  rw [map_smul,real_inner_smul_left,real_inner_smul_right,norm_smul,
    Real.norm_of_nonneg hc.le,mul_pow] at hh
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hc)
  linear_combination hh

lemma test_ind {x y u v : E} (ux : inner ℝ u x=1) (uy : inner ℝ u y=0)
    (vx : inner ℝ v x=0) (vy : inner ℝ v y=1) (a b : ℝ) (h : a≠0 ∨ b≠0) :
    a • x + b • y ≠ 0 := by
  intro he
  have e1 := congrArg (inner ℝ u) he
  have e2 := congrArg (inner ℝ v) he
  simp only [inner_add_right,real_inner_smul_right,ux,uy,vx,vy,mul_zero,mul_one,zero_add,
    inner_zero_right] at e1 e2
  rcases h with h|h
  · exact h (by linarith)
  exact h (by linarith)
end TF45
