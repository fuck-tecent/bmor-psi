import Conjectures.Tfc.Tf051.Bounds

open Real Set Tf051Proof

namespace TF52

private theorem entropyLower {m : ℝ} (hm : 1 < m) (hu : m < 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 0 < x →
      0 ≤ 2*log x + 3 + K*m*(m-1)*x^(m-2) := by
  have hm0 := zero_lt_one.trans hm
  have hd := sub_pos.mpr hu
  have hp := sub_pos.mpr hm
  let K := 2/(2-m)/m/(m-1)
  have hK : K*m*(m-1) = 2/(2-m) := by unfold K; field_simp
  refine ⟨K,by unfold K; positivity,fun x hx => ?_⟩
  have h := log_le_sub_one_of_pos (rpow_pos_of_pos hx (m-2))
  rw [log_rpow hx] at h
  rw [hK]
  field_simp
  linarith only [h,hd]

-- The curvature subtraction follows Dot042.scalar_curvature in Tf042.Obstruction.
theorem scalar {m : ℝ} (hm : 1 < m) (hu : m < 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ A t a b R : ℝ, 0 ≤ t → 0 ≤ A-t*K →
      0 ≤ a → 0 ≤ b → 0 < R → a ≤ R → b ≤ R →
      (A-t*K)*m*(m-1)*R^(m-2)*(a-b)^2/8 ≤
        A*((a^m+b^m)/2-((a+b)/2)^m)+t*((ent a+ent b)/2-ent ((a+b)/2)) := by
  obtain ⟨K,hK,hbound⟩ := entropyLower hm hu
  refine ⟨K,hK,?_⟩
  intro A t a b R ht hA ha hb _hr har hbr
  let k := (A-t*K)*m*(m-1)*R^(m-2)
  let F := fun x : ℝ => A*x^m + t*ent x - k/2*x^2
  let D := fun x : ℝ => A*(m*x^(m-1)) + t*(2*x*log x + x) - k*x
  let E := fun x : ℝ => A*(m*((m-1)*x^(m-1-1))) + t*(2*log x + 3) - k
  have hm0 := zero_lt_one.trans hm
  have hcont : Continuous F :=
    ((continuous_const.mul (continuous_id.rpow_const fun _ => Or.inr hm0.le)).add
      (continuous_const.mul ent_cont)).sub (continuous_const.mul (continuous_id.pow 2))
  have hD (x) (hx : x ∈ interior (Icc 0 R)) :
      HasDerivWithinAt F (D x) (interior (Icc 0 R)) x := by
    rw [interior_Icc] at hx
    have hx' := hx.1.ne'
    apply HasDerivAt.hasDerivWithinAt
    convert (((Real.hasDerivAt_rpow_const (Or.inr hm.le)).const_mul A).add
      ((((hasDerivAt_id' x).pow 2).mul (Real.hasDerivAt_log hx')).const_mul t)).sub
      (((hasDerivAt_id' x).pow 2).const_mul (k/2)) using 1
    · rfl
    simp only [D,Pi.pow_apply]
    field_simp
    ring
  have hE (x) (hx : x ∈ interior (Icc 0 R)) :
      HasDerivWithinAt D (E x) (interior (Icc 0 R)) x := by
    rw [interior_Icc] at hx
    have hx' := hx.1.ne'
    apply HasDerivAt.hasDerivWithinAt
    convert ((((Real.hasDerivAt_rpow_const (p:=m-1) (Or.inl hx')).const_mul m).const_mul A).add
      (((((hasDerivAt_id' x).const_mul 2).mul (Real.hasDerivAt_log hx')).add
        (hasDerivAt_id' x)).const_mul t)).sub ((hasDerivAt_id' x).const_mul k) using 1
    unfold E
    field_simp
    ring
  have hcv : ConvexOn ℝ (Icc 0 R) F := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _) hcont.continuousOn hD hE
    intro x hx
    rw [interior_Icc] at hx
    have h1 := mul_nonneg ht (hbound x hx.1)
    have h2 := mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos hx.1 hx.2.le (sub_nonpos.mpr hu.le))
      (mul_nonneg (mul_nonneg hA hm0.le) (sub_nonneg.mpr hm.le))
    unfold E k
    rw [show m-1-1=m-2 by ring]
    linarith only [h1,h2]
  have hh := hcv.2 (show a ∈ Icc 0 R from ⟨ha,har⟩)
    (show b ∈ Icc 0 R from ⟨hb,hbr⟩)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [F,smul_eq_mul,k,show (1:ℝ)/2*a+1/2*b=(a+b)/2 by ring] at hh
  linarith only [hh]

end TF52
