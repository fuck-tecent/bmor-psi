import Conjectures.Goldbach.Ogp13DominantTail.OgDefs

noncomputable section
namespace OG

open Finset Polynomial

/- A term with polynomial p needs at most deg p + 1 shift differences
to vanish. The zero polynomial needs none. -/
private def cost (p : Polynomial ℂ) : ℕ :=
  if p = 0 then 0 else p.natDegree + 1

private def step (w z : ℂ) (p : Polynomial ℂ) : Polynomial ℂ :=
  C z * taylor 1 p - C w * p

private theorem step_le (w z : ℂ) (p : Polynomial ℂ) :
    (step w z p).natDegree ≤ p.natDegree := by
  apply (natDegree_sub_le _ _).trans
  exact max_le ((natDegree_C_mul_le _ _).trans_eq (natDegree_taylor _ _))
    (natDegree_C_mul_le _ _)

private theorem cost_step (w z : ℂ) (p : Polynomial ℂ) :
    cost (step w z p) ≤ cost p := by
  by_cases hp : p = 0
  · simp [hp, step, cost]
  unfold cost
  rw [ite_eq_right hp]
  split
  · exact Nat.zero_le _
  · exact Nat.succ_le_succ (step_le w z p)

private theorem cost_drop (z : ℂ) {p : Polynomial ℂ} (hp : p ≠ 0) :
    cost (step z z p) < cost p := by
  unfold cost
  rw [ite_eq_right hp]
  split
  · exact Nat.succ_pos _
  next h =>
    apply Nat.succ_lt_succ
    refine lt_of_le_of_ne (step_le z z p) ?_
    intro he
    apply leadingCoeff_ne_zero.mpr h
    rw [leadingCoeff, he]
    simp [step, coeff_C_mul]

private theorem exp_step {ι : Type} [Fintype ι] (z : ι → ℂ)
    (q : ι → Polynomial ℂ) (w : ℂ) (n : ℕ) :
    expSum z (fun i => step w (z i) (q i)) n =
      expSum z q (n+1) - w * expSum z q n := by
  unfold expSum
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [step, eval_sub, eval_mul, eval_C, taylor_eval, Nat.cast_add, Nat.cast_one, pow_succ]
  ring

private theorem exp_zero {ι : Type} [Fintype ι] (z : ι → ℂ)
    (q : ι → Polynomial ℂ) (m : ℕ) (hd : (∑ i, cost (q i)) ≤ m)
    (he : ∀ n < m, expSum z q n = 0) : ∀ n : ℕ, expSum z q n = 0 := by
  induction m using Nat.strong_induction_on generalizing q with
  | ind m ih =>
    by_cases hq : ∀ i, q i = 0
    · simp [expSum, hq]
    push Not at hq
    obtain ⟨j, hj⟩ := hq
    let q' := fun i => step (z j) (z i) (q i)
    have hlt : (∑ i, cost (q' i)) < m := by
      refine lt_of_lt_of_le ?_ hd
      exact sum_lt_sum (fun i _ => cost_step _ _ _) ⟨j, mem_univ _, cost_drop _ hj⟩
    have hz : ∀ n : ℕ, expSum z q' n = 0 := by
      apply ih _ hlt q' le_rfl
      intro n hn
      unfold q'
      rw [exp_step, he _ (by omega), he n (by omega), mul_zero, sub_zero]
    intro n
    induction n with
    | zero => exact he 0 (by omega)
    | succ n hn =>
      have h := hz n
      unfold q' at h
      rw [exp_step, hn, mul_zero, sub_zero] at h
      exact h

theorem exp_match {ι κ : Type} [Fintype ι] [Fintype κ]
    {z : ι → ℂ} {q : ι → Polynomial ℂ} {y : κ → ℂ} {b : κ → Polynomial ℂ} {K : ℕ}
    (hq : ∀ i, (q i).natDegree < K) (hb : ∀ i, (b i).natDegree < K)
    (he : ∀ n < (Fintype.card ι + Fintype.card κ) * K, expSum z q n = expSum y b n) :
    ∀ n : ℕ, expSum z q n = expSum y b n := by
  let Q : ι ⊕ κ → Polynomial ℂ := Sum.elim q (fun j => - b j)
  have hQ (i) : cost (Q i) ≤ K := by
    have hi : (Q i).natDegree < K := by
      cases i with
      | inl i => exact hq i
      | inr j => simpa [Q] using hb j
    unfold cost
    split <;> omega
  have hd : (∑ i, cost (Q i)) ≤ (Fintype.card ι + Fintype.card κ) * K := by
    simpa [Fintype.card_sum] using sum_le_sum (s := univ) (fun i _ => hQ i)
  have hs (n : ℕ) : expSum (Sum.elim z y) Q n = expSum z q n - expSum y b n := by
    simp [expSum, Q, Fintype.sum_sum_type, sub_eq_add_neg]
  have hz := exp_zero (Sum.elim z y) Q _ hd (fun n hn => (hs n).trans (sub_eq_zero.mpr (he n hn)))
  exact fun n => sub_eq_zero.mp ((hs n).symm.trans (hz n))

end OG
