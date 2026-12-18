import Mathlib

theorem Conjectures.Goldbach.Gs02ThirdMomentEnvelope : (by
  classical
  exact
    ∀ (S : Finset ℕ) (A B : ℕ → ℝ), S.Nonempty →
      (∀ i ∈ S, 0 < A i ∧ 0 < B i) →
      let F := fun t : ℝ => ∑ i ∈ S, A i * Real.tanh (B i*t)
      ∀ t : ℝ, 0 ≤ t → t*(∑ i ∈ S, A i*B i) - t^3/3*(∑ i ∈ S, A i*(B i)^3) ≤ F t) := by
  intro S A B _ hp F t ht
  have hd (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
    have hn := (Real.cosh_pos x).ne'
    simp only [show Real.tanh = fun y => Real.sinh y / Real.cosh y from
      funext Real.tanh_eq_sinh_div_cosh]
    convert (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hn using 1
    field_simp
    <;> ring
  have upper : Monotone (fun x : ℝ => x - Real.tanh x) :=
    monotone_of_hasDerivAt_nonneg (f' := fun x => 1 - (1 - Real.tanh x ^ 2))
      (fun x => (hasDerivAt_id' x).sub (hd x)) (fun x => by
        change 0 ≤ 1 - (1 - Real.tanh x ^ 2)
        linarith [sq_nonneg (Real.tanh x)])
  have hd₂ (x : ℝ) : HasDerivAt (fun y => Real.tanh y - (y - y^3/3))
      ((1 - Real.tanh x ^ 2) - (1 - 3 * x ^ (3 - 1) * 1 / 3)) x :=
    (hd x).sub ((hasDerivAt_id' x).sub (((hasDerivAt_id' x).pow 3).div_const 3))
  have lower : MonotoneOn (fun y : ℝ => Real.tanh y - (y - y^3/3)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun x _ => (hd₂ x).continuousAt.continuousWithinAt)
      (fun x _ => (hd₂ x).differentiableAt.differentiableWithinAt)
    intro x hx
    have hx' : 0 ≤ x := interior_subset hx
    have hu := upper hx'
    simp only [Real.tanh_zero, sub_zero] at hu
    have hn : 0 ≤ Real.tanh x := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_nonneg (Real.sinh_nonneg_iff.mpr hx') (Real.cosh_pos x).le
    rw [(hd₂ x).deriv]
    norm_num
    <;> nlinarith [sq_le_sq₀ hn hx' |>.mpr (sub_nonneg.mp hu)]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have hx := mul_nonneg (hp i hi).2.le ht
  have h := lower (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp only [Real.tanh_zero, zero_pow (by decide : 3 ≠ 0), zero_div, sub_zero] at h
  convert mul_le_mul_of_nonneg_left (sub_nonneg.mp h) (hp i hi).1.le using 1
  <;> ring
