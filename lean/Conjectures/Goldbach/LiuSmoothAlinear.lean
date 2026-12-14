import Mathlib

/- Adapted from quietsmile's LiuPcAlinear proof, upstream commit
f3f82d486130b8122c9ad392283f5b35256b7548.
The argument uses the diagonal estimate directly and is valid for smooth weights. -/

theorem Conjectures.Goldbach.LiuSmoothAlinear : (by
  classical
  exact
    let twin : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1
    let S : ℕ → ℝ := fun n => if Even n then 2*twin*∏ p ∈ n.primeFactors, if 2<p then ((p:ℝ)-1)/(p-2:ℝ) else 1 else 0
    let V := fun n : ℕ => ArithmeticFunction.vonMangoldt n
    let R := fun (W : ℝ → ℂ) (X : ℝ) (h : ℕ) => ∑ m ∈ Finset.Icc 1 (h-1), (V m:ℂ)*V (h-m)*W (m/X)*star (W ((h-m:ℕ)/X))
    let Good := fun W : ℝ → ℂ => ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) W ∧ HasCompactSupport W ∧ tsupport W ⊆ Set.Ioi 0
    let Small := fun W : ℝ → ℂ => Good W ∧ tsupport W ⊆ Set.Ioo 0 1
    let D := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in (0:ℝ)..y, W u*star (W (y-u))
    let J := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in Set.Ioi (0:ℝ), W (u+y)*star (W u)
    let Diag := ∀ W, Small W → ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧ ∃ M : ℕ, ∀ n : ℕ, M≤n →
      ‖R W n n - (n:ℂ)*S n*D W 1‖ ≤ C*(n:ℝ)^((1:ℝ)/2+ε)
    Diag → ∀ W, Small W → D W 1 ≠ 0 → ∃ c : ℝ, 0<c ∧ ∃ M : ℕ, ∀ n : ℕ, M≤n → Even n → c*n ≤ ‖R W n n‖) := by

  intro twin S V R Good Small D J Diag hdiag W hw hd
  let f : ℕ → ℝ := fun p => if p.Prime ∧ 2 < p then 1/((p : ℝ)-1)^2 else 0
  have hs : Summable f := by
    rw [← summable_nat_add_iff 1]
    refine (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).of_nonneg_of_le ?_ ?_
    · intro n
      unfold f
      split <;> positivity
    · intro n
      simp only [f, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      split
      · exact le_rfl
      · positivity
  have hp (p : ℕ) : 0 < 1 + -f p := by
    unfold f
    split
    · next h =>
      have h2 : (2:ℝ) < p := by exact_mod_cast h.2
      have hsq : 1 < ((p:ℝ)-1)^2 := by nlinarith
      rw [← sub_eq_add_neg]
      exact sub_pos.mpr ((div_lt_one (by linarith : 0 < ((p:ℝ)-1)^2)).mpr hsq)
    · norm_num
  have ht : 0 < twin := by
    have hprod := Real.rexp_tsum_eq_tprod hp (Real.summable_log_one_add_of_summable hs.neg)
    have heq : twin = ∏' p : ℕ, (1 + -f p) := by
      apply tprod_congr
      intro p
      unfold f
      split <;> simp [sub_eq_add_neg]
    rw [heq, ← hprod]
    exact Real.exp_pos _
  have hS (n : ℕ) (he : Even n) : 2*twin ≤ S n := by
    unfold S
    rw [ite_eq_left he]
    apply le_mul_of_one_le_right (by positivity)
    apply Finset.one_le_prod₀
    intro p _
    split
    · next h =>
      have h2 : (2:ℝ) < p := by exact_mod_cast h
      exact (one_le_div (by linarith : 0 < (p:ℝ)-2)).mpr (by linarith)
    · exact le_rfl
  obtain ⟨C, hC, M, hM⟩ := hdiag W hw (1/4) (by norm_num)
  let c := twin * ‖D W 1‖
  have hc : 0 < c := mul_pos ht (norm_pos_iff.mpr hd)
  have hlim : Filter.Tendsto (fun n : ℕ => (n:ℝ)^((1:ℝ)/4)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hlim.eventually (Filter.eventually_ge_atTop (C/c)))
  refine ⟨c, hc, max M N, ?_⟩
  intro n hn he
  obtain ⟨hm, hn'⟩ := max_le_iff.mp hn
  have hn0 : 0 < (n:ℝ) := by
    have hlt : 0 < (n:ℝ)^((1:ℝ)/4) := lt_of_lt_of_le (div_pos hC hc) (hN n hn')
    by_contra! h
    rw [le_antisymm h (Nat.cast_nonneg _), Real.zero_rpow (by norm_num)] at hlt
    exact lt_irrefl _ hlt
  have herr : C * (n:ℝ)^((1:ℝ)/2+1/4) ≤ c * n := by
    calc
      _ ≤ c * (n:ℝ)^((1:ℝ)/4) * (n:ℝ)^((1:ℝ)/2+1/4) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (div_le_iff₀' hc).mp (hN n hn')
      _ = c * n := by
        rw [mul_assoc, ← Real.rpow_add hn0, show (1:ℝ)/4+(1/2+1/4)=1 by norm_num, Real.rpow_one]
  have hmain : 2 * (c * n) ≤ ‖(n:ℂ)*S n*D W 1‖ := by
    rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ = (n:ℝ) * (2*twin) * ‖D W 1‖ := by unfold c; ring
      _ ≤ _ := by gcongr; exact (hS n he).trans (le_abs_self _)
  have hdiff := norm_sub_norm_le ((n:ℂ)*S n*D W 1) (R W n n)
  rw [norm_sub_rev] at hdiff
  linarith only [hmain, hdiff.trans ((hM n hm).trans herr)]
