import Mathlib
open Real Set
namespace DoubledUpper
private theorem step {F G:ℝ→ℝ} (h0:F 0=0) (hd:∀ x, HasDerivAt F (G x) x) (hg:∀ x:ℝ,0≤x→0≤G x) :
    ∀ x:ℝ,0≤x→0≤F x := by
  have hm : MonotoneOn F (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Differentiable.continuous (fun x => (hd x).differentiableAt)).continuousOn
    · intro x _;exact (hd x).differentiableAt.differentiableWithinAt
    · intro x hx;rw [interior_Ici] at hx;rw [(hd x).deriv];exact hg x (le_of_lt hx)
  intro x hx
  simpa only [h0] using hm (Set.mem_Ici.mpr (le_refl 0) : (0:ℝ)∈Ici 0) (mem_Ici.mpr hx) hx
theorem cos10 (x:ℝ) : 0 ≤ x^10/3628800-x^8/40320+x^6/720-x^4/24+x^2/2-1+cos x := by
  have h0 (x:ℝ) (_:0≤x) : 0≤1-cos x := sub_nonneg.mpr (cos_le_one x)
  have h1 : ∀ x:ℝ,0≤x→0≤x-sin x := by
    refine step (F:=fun x:ℝ=>x-sin x) (G:=fun x:ℝ=>1-cos x) (by norm_num) ?_ h0
    intro x
    convert ((hasDerivAt_id x).sub (hasDerivAt_sin x)) using 1 <;> (try funext y) <;> (try simp only [Pi.sub_apply,Pi.add_apply,Pi.pow_apply,id_eq]) <;> ring
  have h2 : ∀ x:ℝ,0≤x→0≤x^2/2-1+cos x := by
    refine step (F:=fun x:ℝ=>x^2/2-1+cos x) (G:=fun x:ℝ=>x-sin x) (by norm_num) ?_ h1
    intro x
    convert (((((hasDerivAt_id x).pow 2).div_const 2).sub (hasDerivAt_const x (1:ℝ))).add (hasDerivAt_cos x)) using 1 <;> (try funext y) <;> (try simp only [Pi.sub_apply,Pi.add_apply,Pi.pow_apply,id_eq]) <;> ring
  have h3 : ∀ x:ℝ,0≤x→0≤x^3/6-x+sin x := by
    refine step (F:=fun x:ℝ=>x^3/6-x+sin x) (G:=fun x:ℝ=>x^2/2-1+cos x) (by norm_num) ?_ h2
    intro x
    convert (((((hasDerivAt_id x).pow 3).div_const 6).sub (hasDerivAt_id x)).add (hasDerivAt_sin x)) using 1 <;> (try funext y) <;> (try simp only [Pi.sub_apply,Pi.add_apply,Pi.pow_apply,id_eq]) <;> ring
  have h4 : ∀ x:ℝ,0≤x→0≤x^4/24-x^2/2+1-cos x := by
    refine step (F:=fun x:ℝ=>x^4/24-x^2/2+1-cos x) (G:=fun x:ℝ=>x^3/6-x+sin x) (by norm_num) ?_ h3
    intro x
    convert ((((((hasDerivAt_id x).pow 4).div_const 24).sub (((hasDerivAt_id x).pow 2).div_const 2)).add (hasDerivAt_const x (1:ℝ))).sub (hasDerivAt_cos x)) using 1 <;> (try funext y) <;> (try simp only [Pi.sub_apply,Pi.add_apply,Pi.pow_apply,id_eq]) <;> ring
  have h5 : ∀ x:ℝ,0≤x→0≤x^5/120-x^3/6+x-sin x := by
    refine step (F:=fun x:ℝ=>x^5/120-x^3/6+x-sin x) (G:=fun x:ℝ=>x^4/24-x^2/2+1-cos x) (by norm_num) ?_ h4
    intro x
    convert ((((((hasDerivAt_id x).pow 5).div_const 120).sub (((hasDerivAt_id x).pow 3).div_const 6)).add (hasDerivAt_id x)).sub (hasDerivAt_sin x)) using 1 <;> (try funext y) <;> (try simp only [Pi.sub_apply,Pi.add_apply,Pi.pow_apply,id_eq]) <;> ring
  have h6 : ∀ x:ℝ,0≤x→0≤x^6/720-x^4/24+x^2/2-1+cos x := by
    refine step (F:=fun x:ℝ=>x^6/720-x^4/24+x^2/2-1+cos x) (G:=fun x:ℝ=>x^5/120-x^3/6+x-sin x) (by norm_num) ?_ h5
    intro x
    convert (((((((hasDerivAt_id x).pow 6).div_const 720).sub (((hasDerivAt_id x).pow 4).div_const 24)).add (((hasDerivAt_id x).pow 2).div_const 2)).sub (hasDerivAt_const x (1:ℝ))).add (hasDerivAt_cos x)) using 1 <;> (try funext y) <;> (try simp only [Pi.sub_apply,Pi.add_apply,Pi.pow_apply,id_eq]) <;> ring
  have h7 : ∀ x:ℝ,0≤x→0≤x^7/5040-x^5/120+x^3/6-x+sin x := by
    refine step (F:=fun x:ℝ=>x^7/5040-x^5/120+x^3/6-x+sin x) (G:=fun x:ℝ=>x^6/720-x^4/24+x^2/2-1+cos x) (by norm_num) ?_ h6
    intro x
    convert (((((((hasDerivAt_id x).pow 7).div_const 5040).sub (((hasDerivAt_id x).pow 5).div_const 120)).add (((hasDerivAt_id x).pow 3).div_const 6)).sub (hasDerivAt_id x)).add (hasDerivAt_sin x)) using 1 <;> (try funext y) <;> (try simp only [Pi.sub_apply,Pi.add_apply,Pi.pow_apply,id_eq]) <;> ring
  have h8 : ∀ x:ℝ,0≤x→0≤x^8/40320-x^6/720+x^4/24-x^2/2+1-cos x := by
    refine step (F:=fun x:ℝ=>x^8/40320-x^6/720+x^4/24-x^2/2+1-cos x) (G:=fun x:ℝ=>x^7/5040-x^5/120+x^3/6-x+sin x) (by norm_num) ?_ h7
    intro x
    convert ((((((((hasDerivAt_id x).pow 8).div_const 40320).sub (((hasDerivAt_id x).pow 6).div_const 720)).add (((hasDerivAt_id x).pow 4).div_const 24)).sub (((hasDerivAt_id x).pow 2).div_const 2)).add (hasDerivAt_const x (1:ℝ))).sub (hasDerivAt_cos x)) using 1 <;> (try funext y) <;> (try simp only [Pi.sub_apply,Pi.add_apply,Pi.pow_apply,id_eq]) <;> ring
  have h9 : ∀ x:ℝ,0≤x→0 ≤ x^9/362880-x^7/5040+x^5/120-x^3/6+x-sin x := by
    refine step (F:=fun x:ℝ=>x^9/362880-x^7/5040+x^5/120-x^3/6+x-sin x) (G:=fun x:ℝ=>x^8/40320-x^6/720+x^4/24-x^2/2+1-cos x) (by norm_num) ?_ h8
    intro x
    convert ((((((((hasDerivAt_id x).pow 9).div_const 362880).sub (((hasDerivAt_id x).pow 7).div_const 5040)).add (((hasDerivAt_id x).pow 5).div_const 120)).sub (((hasDerivAt_id x).pow 3).div_const 6)).add (hasDerivAt_id x)).sub (hasDerivAt_sin x)) using 1 <;> (try funext y) <;> (try simp only [Pi.sub_apply,Pi.add_apply,Pi.pow_apply,id_eq]) <;> ring
  have h10 : ∀ x:ℝ,0≤x→0 ≤ x^10/3628800-x^8/40320+x^6/720-x^4/24+x^2/2-1+cos x := by
    refine step (F:=fun x:ℝ=>x^10/3628800-x^8/40320+x^6/720-x^4/24+x^2/2-1+cos x) (G:=fun x:ℝ=>x^9/362880-x^7/5040+x^5/120-x^3/6+x-sin x) (by norm_num) ?_ h9
    intro x
    convert (((((((((hasDerivAt_id x).pow 10).div_const 3628800).sub (((hasDerivAt_id x).pow 8).div_const 40320)).add (((hasDerivAt_id x).pow 6).div_const 720)).sub (((hasDerivAt_id x).pow 4).div_const 24)).add (((hasDerivAt_id x).pow 2).div_const 2)).sub (hasDerivAt_const x (1:ℝ))).add (hasDerivAt_cos x)) using 1 <;> (try funext y) <;> (try simp only [Pi.sub_apply,Pi.add_apply,Pi.pow_apply,id_eq]) <;> ring
  rcases le_total 0 x with h|h
  · exact h10 x h
  · have H := h10 (-x) (neg_nonneg.mpr h); rw [cos_neg] at H;linarith only [H]

theorem sinc_upper (t:ℝ) : sinc t ^ 2 ≤ 1-t^2/3+2*t^4/45-t^6/315+2*t^8/14175 := by
  by_cases ht:t=0
  · simp [ht]
  rw [sinc_of_ne_zero ht,div_pow,div_le_iff₀ (sq_pos_of_ne_zero ht)]
  have h := cos10 (2*t)
  rw [Real.cos_two_mul] at h
  nlinarith only [h,Real.sin_sq_add_cos_sq t]
end DoubledUpper
