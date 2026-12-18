import Mathlib

namespace X10
namespace Upper
open Polynomial Finset

noncomputable def ck : ℕ → ℝ[X]
  | 0 => 1 - X^2
  | a+1 => C 2 * (ck a)^2 - 1

noncomputable def pk : ℕ → ℝ[X]
  | 0 => 1
  | a+1 => pk a * ck a

lemma degs (a : ℕ) :
    (ck a).natDegree ≤ 2*2^a ∧ (pk a).natDegree + 2 ≤ 2*2^a := by
  induction a with
  | zero =>
    rw [ck,pk]
    constructor
    · exact (natDegree_sub_le _ _).trans (by simp)
    · simp
  | succ a ih =>
    rw [ck,pk,pow_succ (2:ℕ) a]
    constructor
    · apply (natDegree_sub_le _ _).trans
      refine max_le ((natDegree_C_mul_le _ _).trans ?_) ?_
      · rw [natDegree_pow]
        omega
      · simp
    · have := natDegree_mul_le (p := pk a) (q := ck a)
      omega

lemma uni (a : ℕ) (x : ℝ) (hx : |x| ≤ 1) :
    |(ck a).eval x| ≤ 1 ∧ |(pk a).eval x| ≤ 1 := by
  induction a with
  | zero =>
    simp only [ck,pk,eval_sub,eval_pow,eval_X,eval_one,abs_one,le_refl,and_true]
    have h := sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2
    apply abs_le.mpr
    constructor <;> nlinarith only [h,sq_nonneg x]
  | succ a ih =>
    simp only [ck,pk,eval_sub,eval_pow,eval_mul,eval_C,eval_one]
    constructor
    · have h := sq_le_sq' (abs_le.mp ih.1).1 (abs_le.mp ih.1).2
      apply abs_le.mpr
      constructor <;> nlinarith only [h,sq_nonneg ((ck a).eval x)]
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) ih.2).trans ih.1

lemma low (a : ℕ) (x : ℝ) (hx : |x| ≤ 1) :
    1 - (ck a).eval x ≤ ((2:ℝ)^a*x)^2 ∧
    1 - (pk a).eval x ≤ ((2:ℝ)^a*x)^2 := by
  induction a with
  | zero =>
    simp only [ck,pk,eval_sub,eval_pow,eval_X,eval_one,pow_zero,one_mul]
    constructor <;> nlinarith only [sq_nonneg x]
  | succ a ih =>
    simp only [ck,pk,eval_sub,eval_pow,eval_mul,eval_C,eval_one,pow_succ (2:ℝ) a]
    constructor
    · nlinarith only [ih.1,sq_nonneg (1 - (ck a).eval x)]
    · obtain ⟨hc,hp⟩ := uni a x hx
      nlinarith only [ih.1,ih.2,sq_nonneg ((2:ℝ)^a*x),
        mul_nonneg (sub_nonneg.mpr (abs_le.mp hp).2) (sub_nonneg.mpr (abs_le.mp hc).2)]

lemma energy (a : ℕ) (x : ℝ) :
    1 - ((ck a).eval x)^2 =
    ((2:ℝ)^a)^2 * (1 - (1-x^2)^2) * ((pk a).eval x)^2 := by
  induction a with
  | zero => simp [ck,pk]
  | succ a ih =>
    simp only [ck,pk,eval_sub,eval_pow,eval_mul,eval_C,eval_one,pow_succ (2:ℝ) a]
    calc
      _ = 4 * ((ck a).eval x)^2 * (1 - ((ck a).eval x)^2) := by ring
      _ = _ := by rw [ih]; ring

lemma high (a : ℕ) (x : ℝ) (hx : |x| ≤ 1) :
    (2:ℝ)^a * |x| * |(pk a).eval x| ≤ 1 := by
  apply (sq_le_sq₀ (by positivity) (by norm_num : (0:ℝ) ≤ 1)).mp
  rw [mul_pow,mul_pow,sq_abs,sq_abs,one_pow]
  have h := sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2
  have hx' : x^2 ≤ 1 - (1-x^2)^2 := by
    nlinarith only [mul_nonneg (sq_nonneg x) (show 0 ≤ 1-x^2 by linarith only [h])]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hx' (sq_nonneg _)) (sq_nonneg _))
  rw [← energy]
  exact sub_le_self _ (sq_nonneg _)

noncomputable def kern (a M : ℕ) : ℝ[X] :=
  ((pk a).comp (C ((M:ℝ)⁻¹) * (X - C (M:ℝ))))^4

lemma deg_kern (a M : ℕ) : (kern a M).natDegree ≤ 8 * 2^a := by
  unfold kern
  rw [natDegree_pow]
  have h : (C ((M:ℝ)⁻¹) * (X - C (M:ℝ))).natDegree ≤ 1 :=
    (natDegree_C_mul_le _ _).trans_eq (natDegree_X_sub_C _)
  have ht := natDegree_comp_le (p := pk a) (q := C ((M:ℝ)⁻¹) * (X - C (M:ℝ)))
  have hb := ht.trans (Nat.mul_le_mul_left _ h)
  rw [mul_one] at hb
  have := (degs a).2
  omega

lemma ev_kern (a M : ℕ) (t : ℝ) :
    (kern a M).eval t = |(pk a).eval ((t-M)/M)|^4 := by
  unfold kern
  rw [eval_pow,eval_comp,eval_mul,eval_C,eval_sub,eval_X,eval_C,← div_eq_inv_mul]
  exact (Even.pow_abs (by decide : Even (4:ℕ)) _).symm

lemma kern_nn (a M : ℕ) (t : ℝ) : 0 ≤ (kern a M).eval t := by
  rw [ev_kern]
  positivity

lemma ker_est (a M b : ℕ) (hb : 0 < b) (hM : M = 2^a * b)
    (t : ℝ) (ht : |t-M| ≤ M) :
    (kern a M).eval t ≤ 1 ∧
    (|t-M| ≤ (b:ℝ)/2 → 1/4 ≤ (kern a M).eval t) ∧
    |t-M|^4 * (kern a M).eval t ≤ (b:ℝ)^4 := by
  have hMb : (M:ℝ) = (2:ℝ)^a * b := by exact_mod_cast hM
  have hMp : (0:ℝ) < M := hMb.symm ▸ by positivity
  have hb' : (0:ℝ) < b := by positivity
  have hx : |(t-M)/M| ≤ 1 := by
    rw [abs_div,abs_of_pos hMp,div_le_iff₀ hMp,one_mul]
    exact ht
  have hs : (2:ℝ)^a * |(t-M)/M| = |t-M|/b := by
    rw [abs_div,abs_of_pos hMp,hMb]
    field_simp
  rw [ev_kern]
  refine ⟨pow_le_one₀ (abs_nonneg _) (uni a _ hx).2,?_,?_⟩
  · intro h
    have hs' : |(2:ℝ)^a*((t-M)/M)| ≤ 1/2 := by
      rw [abs_mul,abs_of_pos (by positivity : (0:ℝ)< 2^a),hs,div_le_iff₀ hb']
      linarith only [h]
    have l := (low a _ hx).2
    have hl : 3/4 ≤ |(pk a).eval ((t-M)/M)| := by
      apply le_trans _ (le_abs_self _)
      linarith only [l,sq_le_sq' (abs_le.mp hs').1 (abs_le.mp hs').2]
    exact (by norm_num : (1:ℝ)/4 ≤ (3/4:ℝ)^4).trans
      (pow_le_pow_left₀ (by norm_num) hl _)
  · rw [← mul_pow]
    have h := high a _ hx
    rw [hs,div_mul_eq_mul_div,div_le_iff₀ hb',one_mul] at h
    exact pow_le_pow_left₀ (by positivity) h _

end Upper
end X10
