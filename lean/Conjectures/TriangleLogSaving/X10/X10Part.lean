import Mathlib

namespace X10
namespace Upper
open Finset Polynomial

noncomputable def atom {M : ℕ} (B : Fin M → Fin M → ℝ) (t : ℕ) : ℝ :=
  ∑ x, ∑ y, if x.val + y.val = t then B x y else 0

noncomputable def cum (u : ℕ → ℝ) (t : ℕ) : ℝ := ∑ i ∈ range t, u i

lemma atom_cum {M : ℕ} (B : Fin M → Fin M → ℝ) (t : ℕ) :
    cum (atom B) t = ∑ x, ∑ y, if x.val + y.val < t then B x y else 0 := by
  unfold cum atom
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp [sum_ite_eq]

lemma atom_eval {M : ℕ} (B : Fin M → Fin M → ℝ) (f : ℕ → ℝ) :
    (∑ t ∈ range (2*M), atom B t * f t) = ∑ x, ∑ y, B x y * f (x.val+y.val) := by
  simp only [atom,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  have hm : x.val+y.val < 2*M := by omega
  simp [sum_ite_eq,hm]

lemma atom_bound {M : ℕ} (hM : 0 < M) (B : Fin M → Fin M → ℝ)
    (hB : ∀ x y, |B x y| ≤ 2/(M:ℝ)^2) (t : ℕ) :
    |atom B t| ≤ 2/(M:ℝ) := by
  unfold atom
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _x : Fin M, 2/(M:ℝ)^2 := by
      refine sum_le_sum fun x _ => ?_
      by_cases h : ∃ y : Fin M, x.val + y.val = t
      · obtain ⟨y,hy⟩ := h
        rw [sum_eq_single_of_mem y (mem_univ _),ite_eq_left hy]
        · exact hB x y
        · intro y' _ hy'
          exact ite_eq_right (fun hxy => hy' (Fin.ext (by omega)))
      · have hx : ∀ y : Fin M, x.val + y.val ≠ t := not_exists.mp h
        simp only [hx,ite_false,sum_const_zero,abs_zero]
        positivity
    _ = _ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp

lemma cum_bound {c : ℝ} (u : ℕ → ℝ) (hu : ∀ i, |u i| ≤ c)
    (s t : ℕ) (hst : s ≤ t) :
    |cum u t - cum u s| ≤ ((t:ℝ)-s)*c := by
  have h : cum u t - cum u s = ∑ i ∈ Ico s t, u i := by
    unfold cum
    exact (sum_Ico_eq_sub _ hst).symm
  rw [h]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i ∈ Ico s t, c := sum_le_sum (fun i _ => hu i)
    _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.cast_sub hst]

lemma cum_lip {c : ℝ} (u : ℕ → ℝ) (hu : ∀ i, |u i| ≤ c)
    (s t : ℕ) :
    |cum u t - cum u s| ≤ |(t:ℝ)-s| * c := by
  rcases le_total s t with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h : (s:ℝ) ≤ t))]
    exact cum_bound u hu _ _ h
  · rw [abs_sub_comm,abs_sub_comm (t:ℝ),abs_of_nonneg (sub_nonneg.mpr
      (Nat.cast_le.mpr h : (t:ℝ) ≤ s))]
    exact cum_bound u hu _ _ h

lemma pol_zero (T s : ℕ) (u : ℕ → ℝ)
    (hu : ∀ j ≤ s, (∑ i ∈ range T, u i * (i:ℝ)^j) = 0)
    (p : ℝ[X]) (hp : p.natDegree ≤ s) :
    (∑ i ∈ range T, u i * p.eval (i:ℝ)) = 0 := by
  simp_rw [eval_eq_sum_range, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun j hj => ?_
  simp_rw [mul_left_comm (u _) (p.coeff j)]
  rw [← mul_sum, hu j (by have := mem_range.mp hj; omega), mul_zero]

lemma diff_zero (T s : ℕ) (u : ℕ → ℝ)
    (hu : ∀ j ≤ s, (∑ i ∈ range T, u i * (i:ℝ)^j) = 0)
    (n : ℕ) (hn : n ≤ s) :
    (∑ i ∈ range T, cum u i * (((i:ℝ)+1)^n - (i:ℝ)^n)) = 0 := by
  have hs : (∑ i ∈ range T, u i * ((i:ℝ)+1)^n) = 0 := by
    have hp : ((X+1)^n : ℝ[X]).natDegree ≤ s := by
      rw [natDegree_pow]
      simpa using hn
    simpa only [eval_pow,eval_add,eval_X,eval_one] using
      pol_zero T s u hu ((X+1)^n) hp
  have hc : cum u T = 0 := by
    simpa [cum] using hu 0 (Nat.zero_le _)
  let f : ℕ → ℝ := fun i => cum u i * (i:ℝ)^n
  have hstep (i : ℕ) : cum u i * (((i:ℝ)+1)^n - (i:ℝ)^n) =
      (f (i+1) - f i) - u i * ((i:ℝ)+1)^n := by
    simp only [f,cum,sum_range_succ,Nat.cast_add,Nat.cast_one]
    ring
  simp_rw [hstep]
  rw [sum_sub_distrib,sum_range_sub,hs]
  have hf : f T = 0 := by rw [show f T = cum u T * (T:ℝ)^n from rfl,hc,zero_mul]
  simp [hf,show f 0 = 0 by simp [f,cum]]

lemma cum_zero (T s : ℕ) (u : ℕ → ℝ)
    (hu : ∀ j ≤ s, (∑ i ∈ range T, u i * (i:ℝ)^j) = 0)
    (n : ℕ) (hn : n < s) :
    (∑ i ∈ range T, cum u i * (i:ℝ)^n) = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have he (i : ℕ) : ((i:ℝ)+1)^(n+1) - (i:ℝ)^(n+1) =
        ∑ j ∈ range (n+1), (i:ℝ)^j * ((n+1).choose j:ℝ) := by
      rw [add_pow,sum_range_succ]
      simp
    have h := diff_zero T s u hu (n+1) hn
    simp_rw [he,mul_sum,← mul_assoc] at h
    rw [sum_comm,sum_range_succ] at h
    have h0 : (∑ j ∈ range n, ∑ i ∈ range T,
        cum u i * (i:ℝ)^j * ((n+1).choose j:ℝ)) = 0 := by
      refine sum_eq_zero fun j hj => ?_
      have hj' := mem_range.mp hj
      rw [← sum_mul,ih j hj' (hj'.trans hn),zero_mul]
    rw [h0,zero_add,← sum_mul] at h
    exact (mul_eq_zero.mp h).resolve_right (ne_of_gt (Nat.cast_pos.mpr
      (Nat.choose_pos (Nat.le_succ _))))

end Upper
end X10
