import Mathlib

private theorem mass_moment {n : ℕ} (μ : Fin n → ℝ) (S : Finset ℕ)
    (X : Fin n → ℕ → ℝ) (good : Finset (Fin n)) (H : ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (hH : 0 < H) (hg : 3/4 ≤ ∑ i ∈ good, μ i)
    (hm : (∑ p ∈ S, ∑ q ∈ S, |∑ i, μ i * X i p * X i q|) ≤ H) :
    1/2 ≤ ∑ i ∈ good.filter (fun i => -2 * Real.sqrt H ≤ ∑ p ∈ S, X i p), μ i := by
  classical
  let F := fun i => ∑ p ∈ S, X i p
  have he : (∑ i, μ i * (F i)^2) ≤ H := by
    calc
      _ = ∑ p ∈ S, ∑ q ∈ S, ∑ i, μ i * X i p * X i q := by
        simp only [F, sq, ← mul_assoc, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ => mul_right_comm _ _ _
      _ ≤ _ := le_trans (Finset.sum_le_sum fun _ _ =>
          Finset.sum_le_sum fun _ _ => le_abs_self _) hm
  let P := fun i => -2 * Real.sqrt H ≤ F i
  have hb : 4 * H * ((∑ i ∈ good, μ i) - ∑ i ∈ good.filter P, μ i) ≤ H := by
    apply le_trans _ (le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ good) (fun i _ _ => mul_nonneg (hμ i) (sq_nonneg (F i)))) he)
    rw [Finset.sum_filter, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : P i
    · rw [ite_eq_left hi, sub_self, mul_zero]
      exact mul_nonneg (hμ i) (sq_nonneg _)
    rw [ite_eq_right hi, sub_zero, mul_comm]
    apply mul_le_mul_of_nonneg_left _ (hμ i)
    have hi' : F i < -2 * Real.sqrt H := lt_of_not_ge hi
    have hh := pow_le_pow_left₀ (show 0 ≤ 2 * Real.sqrt H by positivity)
      (show 2 * Real.sqrt H ≤ -F i by linarith) 2
    rw [mul_pow, Real.sq_sqrt hH.le, neg_sq] at hh
    norm_num at hh
    exact hh
  change 1/2 ≤ ∑ i ∈ good.filter P, μ i
  apply (mul_le_mul_iff_right₀ hH).mp
  linarith only [mul_le_mul_of_nonneg_left hg hH.le, hb]

private theorem factor_est (p x : ℝ) (hp : 11 ≤ p) (hx : 0 ≤ x)
    (h : x ≤ 6 / (p-1)) :
    Real.exp (4/p-x-90*(1/p^2)) ≤ (1-x)/(1-1/p)^4 := by
  have hp0 : 0 < p := by linarith
  have hxp : x*(p-1) ≤ 6 := (le_div_iff₀ (by linarith)).mp h
  have hx6 : x ≤ 3/5 := by nlinarith
  have hx2 : 2*x^2 ≤ 90*(1/p^2) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    nlinarith [show (x*p)^2 ≤ (33/5:ℝ)^2 from
      pow_le_pow_left₀ (by positivity) (by nlinarith) 2]
  have h1 : Real.exp (-x-2*x^2) ≤ 1-x := by
    rw [show -x-2*x^2 = -(2*(x/2+x^2)) by ring, Real.exp_neg, two_mul, Real.exp_add, ← sq]
    apply (inv_le_iff_one_le_mul₀ (by positivity)).mpr
    have h2 : 1 ≤ (1-x)*(x/2+x^2+1)^2 := by
      have h3 : x^3 ≤ (3/5:ℝ)^3 := pow_le_pow_left₀ hx hx6 3
      nlinarith only [mul_nonneg (sq_nonneg x) (show 0 ≤ 5-5*x-4*x^3 by linarith)]
    nlinarith only [h2, mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by positivity) (Real.add_one_le_exp (x/2+x^2)) 2) (show 0 ≤ 1-x by linarith)]
  have hu : 0 < 1-1/p := by rw [sub_pos, div_lt_iff₀ hp0]; linarith
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ Real.exp (4/p-x-90*(1/p^2)) * Real.exp (-(1/p)) ^ 4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le (by linarith [Real.add_one_le_exp (-(1/p))]) 4) (by positivity)
    _ ≤ Real.exp (-x-2*x^2) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
      push_cast
      simp only [div_eq_mul_inv] at hx2 ⊢
      linarith
    _ ≤ _ := h1

private theorem factor_d (p x : ℝ) (hp : 11 ≤ p) (hx : 0 ≤ x)
    (h : x ≤ 2 / (p-1)) :
    Real.exp (-100*(1/p^2)) * ((p-1)/(p-2))^2 ≤ (1-x)/(1-1/p)^4 := by
  have hp0 : 0 < p := by linarith
  have h1 : 0 < p-1 := by linarith
  have h2 : 0 < p-2 := by linarith
  apply le_trans _ (factor_est p x hp hx (h.trans (by gcongr; norm_num)))
  have he : (p-1)/(p-2) ≤ Real.exp (1/(p-2)) := by
    apply le_trans _ (Real.add_one_le_exp _)
    exact le_of_eq (by field_simp; ring)
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 2) (by positivity))
  rw [sq (Real.exp (1/(p-2))), ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have hh : 2/(p-1) + 2/(p-2) ≤ 4/p + 10/p^2 := by
    field_simp
    nlinarith
  simp only [div_eq_mul_inv] at h hh ⊢
  linarith
set_option maxHeartbeats 900000 in

theorem Conjectures.Goldbach.FixedEvenForbiddenRootProductDensity : (by
  classical
  exact ∀ (n : ℕ) (μ : Fin n → ℝ) (P D : Finset ℕ) (ν : Fin n → ℕ → ℕ)
    (good : Finset (Fin n)) (H : ℝ),
    (∀ i, 0 ≤ μ i) → (∑ i, μ i) = 1 →
    D ⊆ P → (∀ p ∈ P, Nat.Prime p ∧ 11 ≤ p) → 0 < H →
    3/4 ≤ (∑ i ∈ good, μ i) →
    (∀ i ∈ good, ∀ p ∈ P, ν i p ≤ if p ∈ D then 2 else 6) →
    let X := fun (i : Fin n) (p : ℕ) => 4/(p : ℝ) - (ν i p : ℝ)/((p : ℝ)-1)
    (∑ p ∈ P \ D, ∑ q ∈ P \ D, |∑ i, μ i * X i p * X i q|) ≤ H →
    let V := fun i => ∏ p ∈ P,
      (1 - (ν i p : ℝ)/((p : ℝ)-1))/(1 - 1/(p : ℝ))^4
    let B := Real.exp (-2*Real.sqrt H - 100*(∑ p ∈ P, 1/(p : ℝ)^2)) *
      (∏ p ∈ D, (((p : ℝ)-1)/((p : ℝ)-2))^2)
    1/2 ≤ (∑ i ∈ good.filter (fun i => B ≤ V i), μ i)) := by
  classical
  intro n μ P D ν good H hμ _ hD hp hH hg hn X hm V B
  apply le_trans (mass_moment μ (P \ D) X good H hμ hH hg hm)
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hμ i)
  intro i hi
  obtain ⟨hi, hsum⟩ := Finset.mem_filter.mp hi
  refine Finset.mem_filter.mpr ⟨hi, ?_⟩
  let t := fun p : ℕ => 1/(p:ℝ)^2
  let y := fun p => (ν i p : ℝ)/((p:ℝ)-1)
  let L := fun p : ℕ => (1-y p)/(1-1/(p:ℝ))^4
  have hh (p : ℕ) (h : p ∈ P) : 11 ≤ (p:ℝ) := by exact_mod_cast (hp p h).2
  have hy (p : ℕ) (h : p ∈ P) : 0 ≤ y p := by
    exact div_nonneg (by positivity) (by linarith [hh p h])
  let a := fun p => X i p - 100*t p
  let c := fun p => -100*t p
  let d := fun p : ℕ => (((p:ℝ)-1)/((p:ℝ)-2))^2
  have HA : Real.exp (∑ p ∈ P \ D, a p) ≤ ∏ p ∈ P \ D, L p := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) ?_
    intro p h
    obtain ⟨h, hd⟩ := Finset.mem_sdiff.mp h
    have hv := hn i hi p h
    rw [if_neg hd] at hv
    apply le_trans _ (factor_est p (y p) (hh p h) (hy p h)
      (div_le_div_of_nonneg_right (by exact_mod_cast hv) (by linarith [hh p h])))
    apply Real.exp_le_exp.mpr
    change X i p - 100*t p ≤ X i p - 90*t p
    linarith [show 0 ≤ t p by unfold t; positivity]
  have HD : Real.exp (∑ p ∈ D, c p) * (∏ p ∈ D, d p) ≤ ∏ p ∈ D, L p := by
    rw [Real.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun p _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) ?_
    intro p h
    have hv := hn i hi p (hD h)
    rw [if_pos h] at hv
    exact factor_d p (y p) (hh p (hD h)) (hy p (hD h))
      (div_le_div_of_nonneg_right (by exact_mod_cast hv) (by linarith [hh p (hD h)]))
  change Real.exp (-2*Real.sqrt H - 100*(∑ p ∈ P, t p)) * (∏ p ∈ D, d p) ≤ ∏ p ∈ P, L p
  rw [← Finset.prod_sdiff hD]
  apply le_trans _ (mul_le_mul HA HD
    (mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg (fun _ _ => sq_nonneg _)))
    ((Real.exp_pos _).le.trans HA))
  rw [← mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg (fun _ _ => sq_nonneg _))
  apply Real.exp_le_exp.mpr
  dsimp only [a,c]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  linarith [Finset.sum_sdiff hD (f := t)]
