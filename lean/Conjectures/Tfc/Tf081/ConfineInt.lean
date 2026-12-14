import Conjectures.Tfc.Tf081.Pot

namespace TF081
open Real MeasureTheory Filter Set Topology

lemma alpha_zero {k e : ℕ→ℝ} (hk : ∀ n,1/2≤k n) (hk' : ∀ n,k n≤2)
    (he0 : Tendsto e atTop (𝓝 0)) : Tendsto (fun n => k n*e n^2) atTop (𝓝 0) := by
  have h := (he0.pow 2).const_mul 2
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at h
  exact squeeze_zero (fun n => mul_nonneg (by linarith [hk n]) (sq_nonneg _))
    (fun n => mul_le_mul_of_nonneg_right (hk' n) (sq_nonneg _)) h

lemma q_seq {k e Q : ℕ → ℝ} {F : ℝ} (hk : ∀ n,1/2 ≤ k n) (hk' : ∀ n,k n ≤ 2) (he : ∀ n, 0<e n) (he0 : Tendsto e atTop (𝓝 0))
    (hQ : Tendsto (fun n => (Q n-1)/(k n*e n^2)) atTop (𝓝 F)) : Tendsto Q atTop (𝓝 1) := by
  have h := (hQ.mul (alpha_zero hk hk' he0)).add_const 1
  rw [mul_zero,zero_add] at h
  apply h.congr'
  filter_upwards with n
  have hkp : 0 < k n := by linarith [hk n]
  rw [div_mul_cancel₀ _ (mul_pos hkp (sq_pos_of_pos (he n))).ne',sub_add_cancel]

lemma secIntegral {k e t Q m : ℕ→ℝ} {x y H : ℕ→ℝ→ℝ} {F c : ℝ}
    (hk : ∀ n,1/2 ≤ k n) (hk' : ∀ n,k n ≤ 2) (he : ∀ n, 0<e n) (he0 : Tendsto e atTop (𝓝 0))
    (hQ : Tendsto (fun n => (Q n-1)/(k n*e n^2)) atTop (𝓝 F))
    (hm : Tendsto (fun n => (m n-1)/(k n*e n^2)) atTop (𝓝 c))
    (hp : ∀ n,0<Q n) (hH : ∀ n, MemLp (H n) 2 volume) (hN : ∀ n, (∫ s, H n s^2)=1)
    (hV : ∀ n, Integrable (fun s=>pot (k n) (e n) (t n) (Q n) (m n) s (x n s) (y n s) * H n s^2) volume)
    (hT : ∀ n, (∫ s,pot (k n) (e n) (t n) (Q n) (m n) s (x n s) (y n s) * H n s^2) ≤ 0) :
    ∃ C : ℝ, ∀ n, Integrable (fun s=>exp (-(k n*e n ^ 2)*s)*sec (k n) (e n) (t n) (x n s) (y n s)*(H n s)^2) volume ∧
      (∫ s, exp (-(k n*e n ^ 2)*s)*sec (k n) (e n) (t n) (x n s) (y n s)*(H n s)^2) ≤ 1+C*(k n*e n^2) := by
  obtain ⟨C,hC⟩ := ((hm.sub hQ).div (q_seq hk hk' he he0 hQ) one_ne_zero).bddAbove_range
  refine ⟨C,?_⟩
  intro n
  have hqn := hp n
  have hen := he n
  have hb := hC (mem_range_self n)
  simp only [←sub_div,sub_sub_sub_cancel_right] at hb
  have hkp : 0 < k n := by linarith [hk n]
  have ht := (div_le_iff₀ (mul_pos hkp (sq_pos_of_pos hen))).mp ((div_le_iff₀ hqn).mp hb)
  let V := fun s => pot (k n) (e n) (t n) (Q n) (m n) s (x n s) (y n s) * H n s^2
  have heq : (fun s=>exp (-(k n*e n ^ 2)*s)*sec (k n) (e n) (t n) (x n s) (y n s)*(H n s)^2) =
      fun s => ((k n*e n^2)/(2*Q n))*V s+(m n/Q n)*H n s^2 := by
    funext s
    unfold V pot
    field_simp
    ring
  rw [heq]
  have h1 := (hV n).const_mul ((k n*e n^2)/(2*Q n))
  have h2 := (hH n).integrable_sq.const_mul (m n/Q n)
  refine ⟨h1.add h2,?_⟩
  rw [integral_add h1 h2,integral_const_mul,integral_const_mul,hN,mul_one]
  exact (add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos (by positivity) (hT n))).trans
    ((div_le_iff₀ hqn).mpr (by linarith only [ht]))

end TF081
