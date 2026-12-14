import Mathlib

theorem Conjectures.Goldbach.Ms07DualStepWeightAndDegreeGapPhaseBasis : (letI := Classical.propDecidable;
(∀ (M : ℕ) (H w : ℕ → ℂ) (delta : ℝ),
  1 ≤ M → 0 ≤ delta →
  (∀ y ∈ Finset.Icc 1 M, ‖H y‖ ≤ 1 ∧ ‖w y‖ ≤ 1) →
  delta ≤ ‖(1 / (M : ℂ)) * ((Finset.Icc 1 M).sum (fun y => w y * H y))‖ →
  let theta : ℕ → ℂ := fun y => star (H y)
  (∀ y ∈ Finset.Icc 1 M, ‖theta y‖ ≤ 1) ∧
  delta ^ 2 ≤ (1 / (M : ℝ)) * ((Finset.Icc 1 M).sum (fun y => (theta y * H y).re))) ∧
(∀ (D : ℕ) (Q : Fin (D + 1) → Polynomial ℝ) (R : Polynomial ℝ),
  1 ≤ D →
  Q 0 = 0 →
  (∀ i : Fin (D + 1), 1 ≤ i.val →
    (Q i).natDegree = i.val ∧ (Q i).leadingCoeff ≠ 0 ∧ (Q i).coeff 0 = 0) →
  R.natDegree ≤ D →
  ∃! beta : Fin (D + 1) → ℝ,
    (Finset.univ : Finset (Fin (D + 1))).sum beta = 0 ∧
    (∀ y : ℝ,
      R.eval y - R.eval 0 =
        (((Finset.univ : Finset (Fin (D + 1))).filter (fun i => 1 ≤ i.val)).sum
          (fun i => beta i * (Q i).eval y))) ∧
    (∀ x y : ℝ,
      ((Finset.univ : Finset (Fin (D + 1))).prod (fun i =>
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (((beta i * (x + (Q i).eval y)) : ℝ) : ℂ)))) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (((R.eval y - R.eval 0) : ℝ) : ℂ))))) := by
  refine ⟨?_, ?_⟩
  · intro M H w delta hM hdelta hHw hd
    have hMpos : (0:ℝ) < M := by exact_mod_cast hM
    refine ⟨fun y hy => by rw [norm_star]; exact (hHw y hy).1, ?_⟩
    have hre : ∀ y, (star (H y) * H y).re = ‖H y‖ ^ 2 := by
      intro y
      rw [RCLike.star_def, Complex.conj_mul']
      norm_cast
    simp only [hre]
    have h1 : ‖(1 / (M : ℂ)) * ((Finset.Icc 1 M).sum (fun y => w y * H y))‖ ≤
        (1 / (M:ℝ)) * (Finset.Icc 1 M).sum (fun y => ‖H y‖) := by
      rw [norm_mul]
      have : ‖(1 / (M : ℂ))‖ = 1 / (M:ℝ) := by
        rw [norm_div, norm_one, Complex.norm_natCast]
      rw [this]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y hy => ?_)
      rw [norm_mul]
      have := (hHw y hy).2
      nlinarith [norm_nonneg (H y), norm_nonneg (w y)]
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.Icc 1 M) (f := fun y => ‖H y‖)
    simp only [Nat.card_Icc, add_tsub_cancel_right] at hcs
    have h2 : delta ^ 2 ≤ ((1 / (M:ℝ)) * (Finset.Icc 1 M).sum (fun y => ‖H y‖)) ^ 2 := by
      have := hd.trans h1
      exact pow_le_pow_left₀ hdelta this 2
    refine h2.trans ?_
    rw [mul_pow]
    have hM2 : (1 / (M:ℝ)) ^ 2 * (M:ℝ) = 1 / (M:ℝ) := by field_simp
    calc (1 / (M:ℝ)) ^ 2 * ((Finset.Icc 1 M).sum (fun y => ‖H y‖)) ^ 2
        ≤ (1 / (M:ℝ)) ^ 2 * ((M:ℝ) * (Finset.Icc 1 M).sum (fun y => ‖H y‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = 1 / (M:ℝ) * (Finset.Icc 1 M).sum (fun y => ‖H y‖ ^ 2) := by
          rw [← mul_assoc, hM2]
  · intro D Q R hD hQ0 hQ hR
    let Mx : Matrix (Fin D) (Fin D) ℝ := fun j i => (Q i.succ).coeff (j.val + 1)
    have hQs : ∀ i : Fin D, (Q i.succ).natDegree = i.val + 1 ∧ (Q i.succ).leadingCoeff ≠ 0 ∧
        (Q i.succ).coeff 0 = 0 := by
      intro i
      have := hQ i.succ (by simp)
      simpa using this
    have hBT : Mx.BlockTriangular id := by
      intro j i hij
      show (Q i.succ).coeff (j.val + 1) = 0
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      rw [(hQs i).1]
      have : i.val < j.val := hij
      omega
    have hdet : Mx.det ≠ 0 := by
      rw [Matrix.det_of_isUpperTriangular hBT, Finset.prod_ne_zero_iff]
      intro j _
      show (Q j.succ).coeff (j.val + 1) ≠ 0
      have h := (hQs j).2.1
      rw [Polynomial.leadingCoeff, (hQs j).1] at h
      exact h
    let rv : Fin D → ℝ := fun j => R.coeff (j.val + 1)
    let bp : Fin D → ℝ := Matrix.mulVec Mx⁻¹ rv
    have hbp : Matrix.mulVec Mx bp = rv := by
      show Matrix.mulVec Mx (Matrix.mulVec Mx⁻¹ rv) = rv
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (Ne.isUnit hdet), Matrix.one_mulVec]
    let PP : (Fin D → ℝ) → Polynomial ℝ := fun g =>
      (Finset.univ : Finset (Fin D)).sum (fun i => Polynomial.C (g i) * Q i.succ)
    have hPPc0 : ∀ g, (PP g).coeff 0 = 0 := by
      intro g
      simp only [PP, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
      exact Finset.sum_eq_zero fun i _ => by rw [(hQs i).2.2, mul_zero]
    have hPPcs : ∀ g (j : Fin D), (PP g).coeff (j.val + 1) = (Matrix.mulVec Mx g) j := by
      intro g j
      simp only [PP, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Matrix.mulVec,
        dotProduct, Mx]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hPPbig : ∀ g (n : ℕ), D < n → (PP g).coeff n = 0 := by
      intro g n hn
      simp only [PP, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt, mul_zero]
      rw [(hQs i).1]
      have := i.isLt
      omega
    have hPPeval : ∀ g y, (PP g).eval y =
        (Finset.univ : Finset (Fin D)).sum (fun i => g i * (Q i.succ).eval y) := by
      intro g y
      simp only [PP, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    have hPPR : PP bp = R - Polynomial.C (R.coeff 0) := by
      ext n
      rw [Polynomial.coeff_sub, Polynomial.coeff_C]
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0; rw [hPPc0]; simp
      · have hn0 : n ≠ 0 := by omega
        rw [if_neg hn0]; rw [sub_zero]
        by_cases hnD : n ≤ D
        · obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
          have hj : j < D := by omega
          have := hPPcs bp ⟨j, hj⟩
          rw [this, hbp]
        · rw [hPPbig bp n (by omega)]
          symm
          apply Polynomial.coeff_eq_zero_of_natDegree_lt
          omega
    have hfilt : ∀ f : Fin (D + 1) → ℝ,
        ((Finset.univ : Finset (Fin (D + 1))).filter (fun i => 1 ≤ i.val)).sum f =
          (Finset.univ : Finset (Fin D)).sum (fun i => f i.succ) := by
      intro f
      rw [Finset.sum_filter, Fin.sum_univ_succ]
      simp
    have hR0 : R.eval 0 = R.coeff 0 := (Polynomial.coeff_zero_eq_eval_zero R).symm
    let beta : Fin (D + 1) → ℝ := Fin.cons (-(Finset.univ.sum bp)) bp
    have hE : ∀ y, R.eval y - R.eval 0 =
        (Finset.univ : Finset (Fin D)).sum (fun i => bp i * (Q i.succ).eval y) := by
      intro y
      rw [← hPPeval, hPPR, Polynomial.eval_sub, Polynomial.eval_C, hR0]
    have hsum0 : (Finset.univ : Finset (Fin (D + 1))).sum beta = 0 := by
      rw [Fin.sum_univ_succ]
      simp [beta]
    refine ⟨beta, ⟨hsum0, ?_, ?_⟩, ?_⟩
    · intro y
      rw [hE y, Finset.sum_filter, Fin.sum_univ_succ]
      simp [beta]
    · intro x y
      rw [← Complex.exp_sum]
      congr 1
      rw [← Finset.mul_sum, ← Complex.ofReal_sum]
      congr 2
      have : (Finset.univ : Finset (Fin (D + 1))).sum (fun i => beta i * (x + (Q i).eval y)) =
          x * (Finset.univ : Finset (Fin (D + 1))).sum beta +
            (Finset.univ : Finset (Fin (D + 1))).sum (fun i => beta i * (Q i).eval y) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, hsum0, mul_zero, zero_add, Fin.sum_univ_succ, hQ0, hE y]
      simp [beta]
    · intro b2 hb2
      obtain ⟨hb2s, hb2e, -⟩ := hb2
      let g2 : Fin D → ℝ := fun i => b2 i.succ
      have hPP2 : PP g2 = PP bp := by
        apply Polynomial.funext
        intro y
        rw [hPPeval, hPPeval, ← hE y, hb2e y, Finset.sum_filter, Fin.sum_univ_succ]
        simp [g2]
      have hg : g2 = bp := by
        have h3 : Matrix.mulVec Mx (g2 - bp) = 0 := by
          rw [Matrix.mulVec_sub]
          funext j
          have := congrArg (fun p : Polynomial ℝ => p.coeff (j.val + 1)) hPP2
          simp only [hPPcs] at this
          simp [this]
        have := Matrix.eq_zero_of_mulVec_eq_zero hdet h3
        exact sub_eq_zero.mp this
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [Fin.sum_univ_succ] at hb2s
        have : (Finset.univ : Finset (Fin D)).sum (fun i => b2 i.succ) = Finset.univ.sum bp := by
          rw [← hg]
        simp only [beta, Fin.cons_zero]
        linarith
      · simp only [beta, Fin.cons_succ]
        exact congrFun hg i
