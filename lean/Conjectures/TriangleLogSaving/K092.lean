import Mathlib

open Real Set MeasureTheory

theorem Conjectures.TriangleLogSaving.K092 : (∀ (C0 A1 C1 C2 : ℝ), 0 < C0 → 0 ≤ A1 → 0 ≤ C1 → 0 ≤ C2 →
  ∃ C : ℝ, 0 < C ∧
    ∀ (N x0 : ℝ) (g0 G0 g1 R1 : ℝ → ℝ),
      16 ≤ N → 2 ≤ x0 → 2 * x0 ≤ N → x0 ≤ C0 * Real.sqrt N * Real.log N →
      G0 1 = 0 →
      (∀ x ∈ Set.Icc (1 : ℝ) x0, HasDerivAt G0 (g0 x) x) →
      (∀ y ∈ Set.Icc (N - x0) N, HasDerivAt R1 (-g1 y) y) →
      ContinuousOn g0 (Set.Icc 1 x0) →
      ContinuousOn g1 (Set.Icc (N - x0) N) →
      (∀ x ∈ Set.Icc (1 : ℝ) x0, |G0 x| ≤ A1 * (1 + Real.sqrt (x * Real.log N))) →
      |R1 (N - x0)| ≤ C1 * Real.sqrt (N * Real.log N) →
      (∀ y ∈ Set.Icc (N - x0) N, |g1 y| ≤ C2) →
      (∫ x in (1 : ℝ)..x0, g0 x * R1 (N - x))
        = G0 x0 * R1 (N - x0) - (∫ x in (1 : ℝ)..x0, G0 x * g1 (N - x)) ∧
      |∫ x in (1 : ℝ)..x0, g0 x * R1 (N - x)|
        ≤ C * Real.rpow N (3 / 4 : ℝ) * (Real.log N) ^ 2) := by

  intro C A B D hc ha hb hd
  let F := A * (1+√C)
  have fp : 0 ≤ F := by unfold F; positivity
  refine ⟨1+F*B+F*D*C,by positivity,?_⟩
  intro N x g G h R hn hx _ hu h₀ hg hr cg ch hG hR hh
  have xp : 1 ≤ x := by linarith
  have np : 0 < N := by linarith
  have hL : 1 ≤ log N := (le_log_iff_exp_le np).mpr (by linarith [exp_one_lt_d9])
  have pl : 0 < log N := by linarith
  have hsub (t) (ht : t ∈ Icc (1:ℝ) x) : N-t ∈ Icc (N-x) N :=
    ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hv : ∀ t ∈ uIcc (1:ℝ) x, HasDerivAt (fun t => R (N-t)) (h (N-t)) t := by
    rw [uIcc_of_le xp]
    intro t ht
    exact ((hr _ (hsub t ht)).comp t ((hasDerivAt_id' t).const_sub N)).congr_deriv (by ring)
  have ic : IntervalIntegrable (fun t => h (N-t)) volume 1 x := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le xp]
    exact ch.comp (continuousOn_const.sub continuousOn_id) hsub
  have ie := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := 1) (b := x) (u := G) (u' := g) (v := fun t => R (N-t)) (v' := fun t => h (N-t))
    (by rw [uIcc_of_le xp]; exact hg) hv
    (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le xp]; exact cg)) ic
  rw [h₀,zero_mul,sub_zero] at ie
  have he := eq_sub_iff_add_eq.mp ie
  rw [add_comm, ← eq_sub_iff_add_eq] at he
  refine ⟨he,?_⟩
  let U := √(√N)*log N
  let V := √N * log N
  have hp : 1 ≤ U := one_le_mul_of_one_le_of_one_le (by
    rw [le_sqrt (by norm_num) (by positivity),one_pow,le_sqrt (by norm_num) np.le]
    linarith) hL
  have up : 0 ≤ U := by linarith
  have vp : 0 ≤ V := by unfold V; positivity
  have gBound (t) (ht : t ∈ Icc (1:ℝ) x) : |G t| ≤ F*U := by
    have hv : √(t*log N) ≤ √C * U := by
      apply (sqrt_le_sqrt (mul_le_mul_of_nonneg_right (ht.2.trans hu) pl.le)).trans
      rw [mul_assoc (C*√N),← sq,sqrt_mul (by positivity),sqrt_mul hc.le,Real.sqrt_sq pl.le]
      unfold U
      exact le_of_eq (by ring)
    apply (hG t ht).trans
    unfold F
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ ha
    linarith
  have rBound : |R (N-x)| ≤ B*V := by
    apply hR.trans
    rw [sqrt_mul np.le]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (sqrt_le_self_iff.mpr (Or.inr hL)) (sqrt_nonneg _)) hb
  have b1 : |G x * R (N-x)| ≤ F*U*(B*V) := by
    rw [abs_mul]
    exact mul_le_mul (gBound x ⟨xp,le_rfl⟩) rBound (abs_nonneg _) (by positivity)
  have b2 : |∫ t in (1:ℝ)..x, G t*h (N-t)| ≤ F*U*D*(C*V) := by
    rw [← Real.norm_eq_abs]
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (show |x-1| ≤ C*V by rw [abs_of_nonneg (by linarith : 0 ≤ x-1)]; unfold V; linarith)
      (by positivity : 0 ≤ F*U*D))
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    have ht' := uIoc_subset_uIcc ht
    rw [uIcc_of_le xp] at ht'
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (gBound t ht') (hh _ (hsub t ht')) (abs_nonneg _) (by positivity)
  have hUV : U * V = N^(3/4:ℝ)*log N^2 := by
    unfold U V
    rw [sqrt_eq_rpow,sqrt_eq_rpow,← rpow_mul np.le,show (3/4:ℝ) = 1/2*(1/2)+1/2 by norm_num,
      Real.rpow_add np]
    ring
  rw [he]
  apply (abs_sub _ _).trans
  apply (add_le_add b1 b2).trans
  change _ ≤ (1+F*B+F*D*C)*N^(3/4:ℝ)*log N^2
  rw [mul_assoc (1+F*B+F*D*C),← hUV]
  linarith only [mul_nonneg up vp]