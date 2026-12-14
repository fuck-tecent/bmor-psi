import Mathlib

open Finset ZMod
open scoped ComplexConjugate

private lemma cycParseval {M : ℕ} [NeZero M] (h : ZMod M → ℂ) :
    ∑ k, ‖dft h k‖ ^ 2 = (M : ℝ) * ∑ n, ‖h n‖ ^ 2 := by
  have aux (n : ZMod M) :
      ∑ k, stdAddChar (-(n * k)) * conj (dft h k) = (M : ℂ) * conj (h n) := by
    calc
      _ = conj (dft (dft h) (-n)) := by
        rw [dft_apply, map_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [smul_eq_mul, map_mul, mul_neg, neg_neg, mul_comm k n,
          AddChar.map_neg_eq_conj]
      _ = _ := by
        rw [dft_dft]
        change conj ((M : ℂ) • h (-(-n))) = _
        rw [neg_neg, smul_eq_mul, map_mul, map_natCast]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_pow, ← Complex.mul_conj']
  calc
    _ = ∑ k, ∑ n, h n * (stdAddChar (-(n * k)) * conj (dft h k)) := by
      refine sum_congr rfl fun k _ => ?_
      conv_lhs => lhs; rw [dft_apply]
      rw [Finset.sum_mul]
      refine sum_congr rfl fun n _ => ?_
      rw [smul_eq_mul, mul_comm _ (h n), mul_assoc]
    _ = _ := by
      rw [sum_comm, Finset.mul_sum]
      refine sum_congr rfl fun n _ => ?_
      rw [← Finset.mul_sum, aux, mul_left_comm]

private lemma cycModulated {M : ℕ} [NeZero M] (f g : ZMod M → ℂ)
    (R : ℝ) (hf : ∀ j : ZMod M, ‖∑ n, stdAddChar (-(j*n)) * f n‖ ≤ R)
    (v : ZMod M) :
    ∑ N : ZMod M, ‖∑ n, f n * stdAddChar (v*n) * g (N-n)‖ ^ 2 ≤
      R ^ 2 * ∑ n, ‖g n‖ ^ 2 := by
  let T := fun N : ZMod M => ∑ n, f n * stdAddChar (v*n) * g (N-n)
  have ht (k : ZMod M) : dft T k =
      (∑ n, stdAddChar (-((k-v)*n)) * f n) * dft g k := by
    rw [dft_apply, Finset.sum_mul]
    simp only [T, smul_eq_mul, Finset.mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun n _ => ?_
    rw [dft_apply, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.subRight n) _ _ fun N => ?_
    rw [smul_eq_mul]
    change _ = _ * (stdAddChar (-((N-n)*k)) * g (N-n))
    have e : -(N*k) + v*n = -((k-v)*n) + -((N-n)*k) := by ring
    calc
      _ = stdAddChar (-(N*k) + v*n) * f n * g (N-n) := by
        rw [AddChar.map_add_eq_mul]
        ring
      _ = _ := by rw [e, AddChar.map_add_eq_mul]; ring
  change ∑ N, ‖T N‖ ^ 2 ≤ _
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < M by exact_mod_cast NeZero.pos M)
  rw [← cycParseval, mul_left_comm (M : ℝ), ← cycParseval, Finset.mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [ht, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hf _) 2)
    (sq_nonneg _)

private lemma cycChord {M : ℕ} [NeZero M] (j : ZMod M) :
    4 * (↑(min j.val (M - j.val)) : ℝ) / M ≤ ‖stdAddChar j - 1‖ := by
  have hm : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have hp := Real.pi_pos
  let d := min j.val (M - j.val)
  have hj := j.val_lt
  have hd : 2 * (d : ℝ) ≤ M := by
    exact_mod_cast (show 2 * d ≤ M by unfold d; omega)
  have hs : Real.sin (Real.pi * j.val / M) = Real.sin (Real.pi * d / M) := by
    rcases le_total j.val (M - j.val) with h | h
    · rw [show d = j.val from min_eq_left h]
    · rw [show d = M - j.val from min_eq_right h, Nat.cast_sub hj.le,
        show Real.pi * ((M : ℝ) - j.val) / M =
          Real.pi - Real.pi * j.val / M by field_simp, Real.sin_pi_sub]
  have he : stdAddChar j =
      Complex.exp (Complex.I * (↑(2 * (Real.pi * j.val / M)) : ℂ)) := by
    rw [stdAddChar_apply, toCircle_apply]
    push_cast
    congr 1
    ring
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    hs, Real.norm_eq_abs]
  have hle : Real.pi * d / M ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hm (by norm_num : (0 : ℝ) < 2)]
    nlinarith [mul_le_mul_of_nonneg_left hd hp.le]
  calc
    _ = 2 * (2 / Real.pi * (Real.pi * d / M)) := by
      change 4 * (d : ℝ) / M = _
      rw [show 2 / Real.pi * (Real.pi * d / M) = 2 * (d : ℝ) / M by
        rw [← mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ hp.ne']]
      ring
    _ ≤ 2 * Real.sin (Real.pi * d / M) :=
      mul_le_mul_of_nonneg_left (Real.mul_le_sin (by positivity) hle) (by norm_num)
    _ ≤ _ := le_abs_self _

private lemma cycWindow {M : ℕ} [NeZero M] (a b : ℕ) (hab : a ≤ b) (hb : b ≤ M)
    (j : ZMod M) :
    ‖(M : ℂ)⁻¹ * dft (fun n : ZMod M =>
      if a ≤ (-n).val ∧ (-n).val < b then (1 : ℂ) else 0) j‖ ≤
    if j.val = 0 then 1 else (2 * (↑(min j.val (M-j.val)) : ℝ))⁻¹ := by
  classical
  have hm : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have eq : dft (fun n : ZMod M =>
      if a ≤ (-n).val ∧ (-n).val < b then (1 : ℂ) else 0) j =
      ∑ i ∈ Ico a b, stdAddChar j ^ i := by
    let p := fun n : ZMod M => if a ≤ n.val ∧ n.val < b then (1 : ℂ) else 0
    change dft (fun n => p (-n)) j = _
    rw [dft_comp_neg p]
    change dft p (-j) = _
    rw [dft_apply]
    unfold p
    simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, mul_neg, neg_neg]
    rw [← sum_filter]
    refine sum_bij' (fun n _ => n.val) (fun i _ => (i : ZMod M))
      (fun n hn => mem_Ico.mpr (mem_filter.mp hn).2) ?_ ?_ ?_ ?_
    · intro i hi
      obtain ⟨ha, hi'⟩ := mem_Ico.mp hi
      rw [mem_filter, val_natCast_of_lt (hi'.trans_le hb)]
      exact ⟨mem_univ _, ha, hi'⟩
    · exact fun n _ => natCast_zmod_val n
    · exact fun i hi => val_natCast_of_lt ((mem_Ico.mp hi).2.trans_le hb)
    · intro n _
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, natCast_zmod_val]
  rw [eq, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
  split
  · rw [div_le_iff₀ hm, one_mul]
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_pow, AddChar.norm_apply, one_pow, sum_const, Nat.card_Ico,
      nsmul_eq_mul, mul_one]
    exact_mod_cast (Nat.sub_le b a).trans hb
  · rename_i hj
    let d := min j.val (M-j.val)
    have hd : (0 : ℝ) < d := by
      exact_mod_cast (show 0 < d by unfold d; have := j.val_lt; omega)
    let S := ∑ i ∈ Ico a b, stdAddChar j ^ i
    have hS : ‖S‖ * (4 * (d : ℝ) / M) ≤ 2 := by
      refine (mul_le_mul_of_nonneg_left (cycChord j) (norm_nonneg S)).trans ?_
      unfold S
      rw [← norm_mul, geom_sum_Ico_mul _ hab]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_pow, norm_pow, AddChar.norm_apply, one_pow, one_pow]
      norm_num
    change ‖S‖ / M ≤ (2 * (d : ℝ))⁻¹
    rw [← one_div, div_le_div_iff₀ hm (by positivity)]
    rw [← mul_div_assoc, div_le_iff₀ hm] at hS
    linarith

private lemma cycWeighted {M : ℕ} [NeZero M] (W : ZMod M → ℝ)
    (C T : ZMod M → ZMod M → ℂ) (B : ℝ)
    (hc : ∀ N j, ‖C N j‖ ≤ W j)
    (ht : ∀ j, ∑ N, ‖T j N‖ ^ 2 ≤ B) :
    ∑ N, ‖∑ j, C N j * T j N‖ ^ 2 ≤ (∑ j, W j) ^ 2 * B := by
  have hw (j : ZMod M) : 0 ≤ W j := (norm_nonneg _).trans (hc 0 j)
  have hw' : 0 ≤ ∑ j, W j := sum_nonneg fun j _ => hw j
  calc
    _ ≤ ∑ N, (∑ j, W j) * ∑ j, W j * ‖T j N‖ ^ 2 := by
      refine sum_le_sum fun N _ => ?_
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
      refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ => hw j)
        (fun j _ => mul_nonneg (hw j) (sq_nonneg _)) ?_
      intro j _
      rw [norm_mul, mul_pow, ← mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hc N j) 2) (sq_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum, sum_comm, sq, mul_assoc, Finset.sum_mul _ W B]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) hw'
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (ht j) (hw j)

private lemma cycExpand {M : ℕ} [NeZero M] (w : ZMod M → ℂ) (n : ZMod M) :
    w n = ∑ j, ((M : ℂ)⁻¹ * dft (fun t => w (-t)) j) * stdAddChar (-(j*n)) := by
  let p := fun t => w (-t)
  calc
    _ = (M : ℂ)⁻¹ * dft (dft p) n := by
      rw [dft_dft]
      change w n = (M : ℂ)⁻¹ * ((M : ℂ) • p (-n))
      rw [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (NeZero.ne _), one_mul]
      simp only [p, neg_neg]
    _ = _ := by
      rw [dft_apply, Finset.mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [smul_eq_mul, mul_comm (stdAddChar _), ← mul_assoc]

theorem Conjectures.Goldbach.FixedEvenCyclicConvolutionAdaptiveIntervalBound : (by
  classical
  exact ∀ (M : ℕ) [NeZero M] (f g : ZMod M → ℂ) (u : ZMod M)
    (a b : ZMod M → ℕ) (R : ℝ), 0 ≤ R →
    (∀ N, a N ≤ b N ∧ b N ≤ M) →
    (∀ j : ZMod M, ‖∑ n : ZMod M, ZMod.stdAddChar (-(j*n)) * f n‖ ≤ R) →
    let H : ℝ := 1 + ∑ j ∈ Finset.Ico 1 M, (2 * (min j (M-j) : ℝ))⁻¹
    (∑ N : ZMod M,
      ‖∑ n : ZMod M, if a N ≤ n.val ∧ n.val < b N then
        f n * ZMod.stdAddChar (u*n) * g (N-n) else 0‖^2) ≤
      H^2 * R^2 * ∑ n : ZMod M, ‖g n‖^2) := by
  classical
  intro M inst f g u a b R _ hab hf H
  let w := fun (N n : ZMod M) =>
    if a N ≤ n.val ∧ n.val < b N then (1 : ℂ) else 0
  let C := fun (N j : ZMod M) => (M : ℂ)⁻¹ * dft (fun n => w N (-n)) j
  let T := fun (j N : ZMod M) =>
    ∑ n, f n * stdAddChar ((u-j)*n) * g (N-n)
  let weight := fun i : ℕ =>
    if i = 0 then (1 : ℝ) else (2 * (↑(min i (M-i)) : ℝ))⁻¹
  let W := fun j : ZMod M => weight j.val
  have hW : ∑ j, W j = H := by
    calc
      _ = ∑ i ∈ Ico 0 M, weight i := by
        refine sum_bij' (fun j _ => j.val) (fun i _ => (i : ZMod M))
          (fun j _ => mem_Ico.mpr ⟨Nat.zero_le _, j.val_lt⟩)
          (fun _ _ => mem_univ _) (fun j _ => natCast_zmod_val j)
          (fun i hi => val_natCast_of_lt (mem_Ico.mp hi).2) (fun _ _ => rfl)
      _ = H := by
        rw [sum_eq_sum_Ico_succ_bot (NeZero.pos M)]
        unfold H
        rw [show weight 0 = 1 by simp [weight]]
        refine congrArg (fun x : ℝ => 1 + x) ?_
        refine sum_congr rfl fun i hi => ?_
        have hi' : i ≠ 0 := Nat.ne_of_gt (mem_Ico.mp hi).1
        simp [weight, hi', Nat.cast_sub (mem_Ico.mp hi).2.le]
  have hc (N j : ZMod M) : ‖C N j‖ ≤ W j :=
    cycWindow (a N) (b N) (hab N).1 (hab N).2 j
  have ht (j : ZMod M) : ∑ N, ‖T j N‖ ^ 2 ≤ R ^ 2 * ∑ n, ‖g n‖ ^ 2 :=
    cycModulated f g R hf (u-j)
  have bound := cycWeighted W C T _ hc ht
  rw [hW, ← mul_assoc] at bound
  refine le_trans (le_of_eq ?_) bound
  refine sum_congr rfl fun N _ => ?_
  have row :
      (∑ n : ZMod M, if a N ≤ n.val ∧ n.val < b N then
        f n * stdAddChar (u*n) * g (N-n) else 0) =
      ∑ j, C N j * T j N := by
    simp only [T, Finset.mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun n _ => ?_
    calc
      _ = w N n * (f n * stdAddChar (u*n) * g (N-n)) := by
        simp only [w, ite_mul, one_mul, zero_mul]
      _ = _ := by
        rw [cycExpand (w N) n, Finset.sum_mul]
        refine sum_congr rfl fun j _ => ?_
        rw [sub_mul u j n, sub_eq_add_neg (u*n) (j*n), AddChar.map_add_eq_mul]
        unfold C
        ring
  rw [row]
