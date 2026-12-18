import Mathlib

namespace PrefixMove
open Finset Polynomial
noncomputable section

def poly (N : ℕ) (d : ℕ → ℂ) : ℂ[X] := ∑ i ∈ Icc 1 N, C (d i) * X^i

def pref (P : ℂ[X]) (k : ℕ) : ℂ := ∑ i ∈ range k, P.coeff i

lemma eval_poly (N : ℕ) (d : ℕ → ℂ) (z : ℂ) :
    (poly N d).eval z = ∑ i ∈ Icc 1 N, d i * z^i := by
  simp [poly, eval_finsetSum]

lemma stable {a : ℂ} (ha : ‖a‖ < 1) {T : ℕ} (p q : ℕ → ℂ)
    (p0 : p 0 = 0) (q0 : q 0 = 0) (pT : p T = 0) (qT : q T = 0)
    (recStep : ∀ k, q k - a * q (k+1) = p (k+1) - star a * p k)
    {M : ℝ} (hM : 0 ≤ M) :
    ((∀ k ≤ T, ‖q k‖ ≤ M) → ∀ k ≤ T, ‖p k‖ ≤ 3*M) ∧
    ((∀ k ≤ T, ‖p k‖ ≤ M) → ∀ k ≤ T, ‖q k‖ ≤ 3*M) := by
  have hd : 0 ≤ 1 - ‖a‖^2 := by nlinarith [norm_nonneg a]
  have hn : ‖1 - a * star a‖ = 1 - ‖a‖^2 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hd]
  have step (b x y : ℂ) (hb : ‖b‖ = ‖a‖) (hx : ‖x‖ ≤ (1+‖a‖)*M) (hy : ‖y‖ ≤ M) :
      ‖b*x + (1-a*star a)*y‖ ≤ (1+‖a‖)*M := by
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul, hb, hn]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx (norm_nonneg a))
      (mul_le_mul_of_nonneg_left hy hd)).trans_eq (by ring)
  have peel (b x y : ℂ) (hb : ‖b‖ = ‖a‖) (hy : ‖y‖ ≤ M)
      (hx : ‖x+b*y‖ ≤ (1+‖a‖)*M) : ‖x‖ ≤ 3*M := by
    have hsub := norm_sub_le (x+b*y) (b*y)
    rw [add_sub_cancel_right, norm_mul, hb] at hsub
    have hu := mul_le_mul ha.le hy (norm_nonneg _) zero_le_one
    linarith only [hsub, hx, hu, mul_le_mul_of_nonneg_right ha.le hM]
  constructor
  · intro hq k hk
    refine peel a (p k) (q k) rfl (hq k hk) ?_
    induction k with
    | zero =>
      rw [p0, q0, mul_zero, add_zero, norm_zero]
      positivity
    | succ k ih =>
      have he : p (k+1) + a*q (k+1) =
          star a * (p k + a*q k) + (1-a*star a)*q k := by
        linear_combination -1 * recStep k
      rw [he]
      exact step _ _ _ (norm_star _) (ih (Nat.le_of_succ_le hk)) (hq k (Nat.le_of_succ_le hk))
  · intro hp k hk
    refine peel (star a) (q k) (p k) (norm_star _) (hp k hk) ?_
    refine Nat.decreasingInduction (n := T)
      (motive := fun j _ => ‖q j + star a * p j‖ ≤ (1+‖a‖)*M) ?_ ?_ hk
    · intro j hj ih
      have he : q j + star a*p j =
          a * (q (j+1) + star a*p (j+1)) + (1-a*star a)*p (j+1) := by
        linear_combination recStep j
      rw [he]
      exact step _ _ _ rfl ih (hp (j+1) hj)
    · rw [pT, qT, mul_zero, add_zero, norm_zero]
      positivity


lemma transfer (P Q : ℂ[X]) (a : ℂ) (h : (X-C a)*Q = (1-C (star a)*X)*P)
    (k : ℕ) : pref Q k - a * pref Q (k+1) = pref P (k+1) - star a * pref P k := by
  have shift (U : ℂ[X]) : pref (X*U) (k+1) = pref U k := by
    unfold pref
    rw [Finset.sum_range_succ']
    simp only [Polynomial.coeff_X_mul, Polynomial.coeff_X_mul_zero, add_zero, zero_add]
  have sub (U V : ℂ[X]) : pref (U-V) (k+1) = pref U (k+1) - pref V (k+1) := by
    simp only [pref, Polynomial.coeff_sub, Finset.sum_sub_distrib]
  have scale (c : ℂ) (U : ℂ[X]) : pref (C c * U) (k+1) = c * pref U (k+1) := by
    simp only [pref, Polynomial.coeff_C_mul, Finset.mul_sum]
  rw [sub_mul, sub_mul, one_mul, mul_assoc (C (star a)) X P] at h
  have e := congrArg (fun U : ℂ[X] => pref U (k+1)) h
  simpa only [sub, scale, shift] using e



private lemma triSum (s : Finset ℕ) (f : ℕ → ℂ[X]) (k : ℕ) :
    pref (∑ i ∈ s, f i) k = ∑ i ∈ s, pref (f i) k := by
  unfold pref
  simp only [Polynomial.finsetSum_coeff]
  exact Finset.sum_comm

private lemma triSingle (u v : ℂ) (i j t : ℕ) :
    pref (C u * X^i * (C v * X^j)) (t+1) = if i+j ≤ t then u*v else 0 := by
  have he : C u * X^i * (C v * X^j) = C (u*v) * X^(i+j) := by
    rw [map_mul, pow_add]
    ring
  rw [he, pref]
  simp only [Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq', Finset.mem_range,
    Nat.lt_succ_iff]

lemma tri (N : ℕ) (a b : ℕ → ℂ) (t : ℕ) :
    pref (poly N a * poly N b) (t+1) =
      ∑ i ∈ Icc 1 N, a i * ∑ j ∈ (Icc 1 N).filter (fun j => i+j ≤ t), b j := by
  unfold poly
  rw [Finset.sum_mul, triSum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.mul_sum, triSum, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro j _
  exact triSingle (a i) (b j) i j t



lemma end_zero (N : ℕ) (a b : ℕ → ℂ) (hb : (∑ i ∈ Icc 1 N, b i) = 0) :
    pref (poly N a * poly N b) (2*N+1) = 0 := by
  rw [tri]
  apply sum_eq_zero
  intro i hi
  have he : (Icc 1 N).filter (fun j => i + j ≤ 2*N) = Icc 1 N := by
    refine filter_true_of_mem ?_
    intro j hj
    have := (mem_Icc.mp hj).2
    have := (mem_Icc.mp hi).2
    omega
  rw [he, hb, mul_zero]

def peak (N : ℕ) (d : ℕ → ℂ) : ℝ :=
  (range (2*N+1)).sup' (by simp) (fun t => ‖∑ i ∈ Icc 1 N, d i *
    ∑ j ∈ (Icc 1 N).filter (fun j => i+j ≤ t), d j‖)

lemma peak_bound (N : ℕ) (d : ℕ → ℂ) :
    0 ≤ peak N d ∧ ∀ k ≤ 2*N+1, ‖pref (poly N d * poly N d) k‖ ≤ peak N d := by
  have H (t : ℕ) (ht : t < 2*N+1) : ‖pref (poly N d * poly N d) (t+1)‖ ≤ peak N d := by
    rw [tri]
    exact le_sup' (f := fun t => ‖∑ i ∈ Icc 1 N, d i *
      ∑ j ∈ (Icc 1 N).filter (fun j => i+j ≤ t), d j‖) (mem_range.mpr ht)
  have hp := (norm_nonneg _).trans (H 0 (by omega))
  refine ⟨hp, ?_⟩
  rintro (_ | k) hk
  · simpa [pref] using hp
  · exact H k (by omega)

lemma peak_le (N : ℕ) (d : ℕ → ℂ) (M : ℝ)
    (h : ∀ k ≤ 2*N+1, ‖pref (poly N d * poly N d) k‖ ≤ M) : peak N d ≤ M := by
  unfold peak
  apply Finset.sup'_le
  intro k hk
  have H := h (k+1) (mem_range.mp hk)
  rw [tri] at H
  exact H

end
end PrefixMove

open PrefixMove Polynomial



theorem Conjectures.TriangleLogSaving.Mx5 : (open scoped Classical in
let move := fun (f g : ℂ → ℂ) => ∃ α : ℂ, ‖α‖ < 1 ∧
  ∀ z : ℂ, (z-α)*g z = (1-(star α)*z)*f z
∀ (N : ℕ) (a b : ℕ → ℂ), 1 ≤ N →
let J := Finset.Icc 1 N
let F := fun (d : ℕ → ℂ) (z : ℂ) => ∑ i ∈ J, d i*z^i
let S := fun (d : ℕ → ℂ) (t : ℕ) =>
  ∑ i ∈ J, d i * ∑ j ∈ J.filter (fun j => i+j ≤ t), d j
let P := fun d => (Finset.range (2*N+1)).sup' (by simp) (fun t => ‖S d t‖)
(∑ i ∈ J, a i) = 0 → (∑ i ∈ J, b i) = 0 →
move (F a) (F b) → P b ≤ 9*P a ∧ P a ≤ 9*P b) := by
  dsimp only
  intro N a b _ ha hb hmove
  obtain ⟨α,hα,H⟩ := hmove
  let A := poly N a
  let B := poly N b
  have hm : (X-C α)*B = (1-C (star α)*X)*A := by
    apply Polynomial.funext
    intro z
    simp only [A,B,eval_mul,eval_sub,eval_X,eval_C,eval_one,eval_poly]
    exact H z
  have h₁ : (X-C α)*(A*B) = (1-C (star α)*X)*(A*A) := by
    rw [mul_left_comm, hm, mul_left_comm A]
  have h₂ : (X-C α)*(B*B) = (1-C (star α)*X)*(A*B) := by
    rw [← mul_assoc, hm, mul_assoc]
  have hA : pref (A*A) (2*N+1) = 0 := end_zero N a a ha
  have hAB : pref (A*B) (2*N+1) = 0 := end_zero N a b hb
  have hB : pref (B*B) (2*N+1) = 0 := end_zero N b b hb
  have z (P : ℂ[X]) : pref P 0 = 0 := by simp [pref]
  have hfirst := @stable α hα (2*N+1) (pref (A*A)) (pref (A*B))
    (z _) (z _) hA hAB (transfer _ _ _ h₁)
  have hsecond := @stable α hα (2*N+1) (pref (A*B)) (pref (B*B))
    (z _) (z _) hAB hB (transfer _ _ _ h₂)
  obtain ⟨a0,ma⟩ := peak_bound N a
  obtain ⟨b0,mb⟩ := peak_bound N b
  change peak N b ≤ 9 * peak N a ∧ peak N a ≤ 9 * peak N b
  constructor
  · have hh := (hfirst a0).2 ma
    have h := (hsecond (mul_nonneg (by norm_num) a0)).2 hh
    exact (peak_le N b _ h).trans_eq (by ring)
  · have hh := (hsecond b0).1 mb
    have h := (hfirst (mul_nonneg (by norm_num) b0)).1 hh
    exact (peak_le N a _ h).trans_eq (by ring)
