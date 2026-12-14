import Conjectures.Goldbach.Ogp13DominantTail.OgDefs

/-! An exponential polynomial on a tail determines the coefficient polynomial
at each nonzero frequency. A shift minus a scalar lowers the degree at that
frequency, and acts injectively on terms of every other frequency. -/

noncomputable section
namespace OG
open Polynomial Finset Filter

private def step (z w : ℂ) (p : ℂ[X]) : ℂ[X] := C z * taylor 1 p - C w * p

private theorem step_eval (z w : ℂ) (p : ℂ[X]) (n : ℕ) :
    (step z w p).eval (n : ℂ) * z ^ n =
      p.eval ((n+1 : ℕ) : ℂ) * z ^ (n+1) - w * (p.eval (n : ℂ) * z ^ n) := by
  rw [step, eval_sub, eval_mul, eval_mul, eval_C, eval_C, taylor_eval,
    Nat.cast_add, Nat.cast_one, pow_succ]
  ring

private theorem step_inj_zero {z w : ℂ} (hzw : z ≠ w) {p : ℂ[X]}
    (h : step z w p = 0) : p = 0 := by
  have hc := congrArg (fun r : ℂ[X] => r.coeff p.natDegree) h
  simp only [step, coeff_sub, coeff_C_mul, coeff_taylor_natDegree, coeff_natDegree,
    coeff_zero, ← sub_mul] at hc
  exact leadingCoeff_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left (sub_ne_zero.mpr hzw))

private theorem step_lower (z : ℂ) {p : ℂ[X]} {D : ℕ}
    (h : p.degree < ↑(D+1)) : (step z z p).degree < ↑D := by
  by_cases hp : p = 0
  · simp [hp, step]
  rw [degree_eq_natDegree hp] at h
  have hd : p.natDegree < D+1 := WithBot.coe_lt_coe.mp h
  apply (degree_lt_iff_coeff_zero _ _).2
  intro j hj
  rw [step, coeff_sub, coeff_C_mul, coeff_C_mul]
  rcases eq_or_lt_of_le (show p.natDegree ≤ j by omega) with he | he
  · rw [← he, coeff_taylor_natDegree, coeff_natDegree, sub_self]
  · rw [coeff_eq_zero_of_natDegree_lt (show (taylor 1 p).natDegree < j by
      rw [natDegree_taylor]; exact he), coeff_eq_zero_of_natDegree_lt he, sub_self]

private theorem zero_of_tail {x : ℂ} (hx : x ≠ 0) (p : ℂ[X])
    (h : ∀ᶠ n : ℕ in atTop, p.eval (n : ℂ) * x ^ n = 0) : p = 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  let g : ℕ → ℂ := fun n => ((n+N : ℕ) : ℂ)
  have hg : Function.Injective g := by
    intro m n he
    exact Nat.add_right_cancel (Nat.cast_injective (R := ℂ) he)
  refine p.eq_zero_of_infinite_isRoot ((Set.infinite_range_of_injective hg).mono ?_)
  rintro _ ⟨n, rfl⟩
  exact (mul_eq_zero.mp (hN (n+N) (by omega))).resolve_right (pow_ne_zero _ hx)

private theorem isolate {ι : Type} {x : ℂ} (hx : x ≠ 0) (z : ι → ℂ)
    (S : Finset ι) (hs : ∀ j ∈ S, x ≠ z j)
    (p : ℂ[X]) (q : ι → ℂ[X])
    (h : ∀ᶠ n : ℕ in atTop, p.eval (n : ℂ) * x ^ n +
      ∑ j ∈ S, (q j).eval (n : ℂ) * z j ^ n = 0) : p = 0 := by
  classical
  induction S using Finset.induction_on generalizing p q with
  | empty => exact zero_of_tail hx p (by simpa using h)
  | @insert j S hj ih =>
    have hne := hs j (mem_insert_self _ _)
    have hs' : ∀ l ∈ S, x ≠ z l := fun l hl => hs l (mem_insert_of_mem hl)
    have hd : ∃ D : ℕ, (q j).degree < ↑D := by
      refine ⟨(q j).natDegree + 1, ?_⟩
      exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))
    obtain ⟨D, hD⟩ := hd
    induction D generalizing p q with
    | zero =>
      have hj0 : q j = 0 := by
        ext m
        rw [coeff_zero]
        exact (degree_lt_iff_coeff_zero _ _).mp hD _ (Nat.zero_le _)
      exact ih hs' p q (by simpa only [sum_insert hj, hj0, eval_zero, zero_mul, zero_add] using h)
    | succ D recD =>
      apply step_inj_zero hne
      refine recD (step x (z j) p) (fun l => step (z l) (z j) (q l)) ?_ (step_lower _ hD)
      filter_upwards [h, (tendsto_add_atTop_nat 1).eventually h] with n hn hn'
      simp only [step_eval, sum_sub_distrib, ← mul_sum]
      linear_combination hn' - z j * hn

private theorem at_frequency {ι : Type} [Fintype ι] (z : ι → ℂ) (q : ι → ℂ[X])
    (h : ∀ᶠ n : ℕ in atTop, expSum z q n = 0) {x : ℂ} (hx : x ≠ 0) :
    (∑ i, if z i = x then q i else 0) = 0 := by
  rw [← sum_filter]
  refine isolate hx z (univ.filter fun j => ¬z j = x)
    (fun j hj => Ne.symm (mem_filter.mp hj).2) _ q ?_
  filter_upwards [h] with n hn
  rw [eval_finsetSum, sum_mul]
  have hsame : (∑ i with z i = x, (q i).eval (n : ℂ) * x ^ n) =
      ∑ i with z i = x, (q i).eval (n : ℂ) * z i ^ n := by
    apply sum_congr rfl
    intro i hi
    rw [(mem_filter.mp hi).2]
  rw [hsame, sum_filter_add_sum_filter_not]
  exact hn

/-- Eventual equality of exponential polynomials forces every nonzero
frequency with nonzero coefficient on the left to match on the right. -/
theorem exp_unique {ι κ : Type} [Fintype ι] [Fintype κ]
    {z : ι → ℂ} {q : ι → Polynomial ℂ} {y : κ → ℂ} {b : κ → Polynomial ℂ}
    (hz : Function.Injective z) (hz0 : ∀ i, z i ≠ 0) (hq : ∀ i, q i ≠ 0)
    (hy : Function.Injective y)
    (he : ∀ᶠ n : ℕ in Filter.atTop, expSum z q n = expSum y b n) :
    ∀ i, ∃ j, z i = y j ∧ q i = b j := by
  classical
  let Z : ι ⊕ κ → ℂ := Sum.elim z y
  let Q : ι ⊕ κ → ℂ[X] := Sum.elim q (fun j => -b j)
  have hzero : ∀ᶠ n : ℕ in atTop, expSum Z Q n = 0 := by
    filter_upwards [he] with n hn
    unfold expSum at hn ⊢
    rw [Fintype.sum_sum_type]
    simp only [Z, Q, Sum.elim_inl, Sum.elim_inr, eval_neg, neg_mul, sum_neg_distrib,
      hn, add_neg_cancel]
  intro i
  have h := at_frequency Z Q hzero (hz0 i)
  rw [Fintype.sum_sum_type] at h
  simp only [Z, Q, Sum.elim_inl, Sum.elim_inr, hz.eq_iff, Fintype.sum_ite_eq'] at h
  by_cases hmem : ∃ j, z i = y j
  · obtain ⟨j, hj⟩ := hmem
    refine ⟨j, hj, ?_⟩
    rw [hj] at h
    simpa only [hy.eq_iff, Fintype.sum_ite_eq', ← sub_eq_add_neg, sub_eq_zero] using h
  · have hn : ∀ j, y j ≠ z i := fun j hyj => hmem ⟨j, hyj.symm⟩
    exact (hq i (by simpa [hn] using h)).elim

end OG
