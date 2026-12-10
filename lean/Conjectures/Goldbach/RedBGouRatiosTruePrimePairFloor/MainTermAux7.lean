import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.MainTermAux6

/-!
Helpers for the MAIN TERM family, part 7: holomorphy and bounds of `Gq` on `Re z > 0`, and the
function `mtPhi = (z-1) × (integrand of Iq)` to which the contour shift of Lemma 2.2 is applied.
-/

namespace GouB2

open Filter

theorem mt_norm_gqTerm_le' (σ₀ : ℝ) (h0 : 0 < σ₀) (h1 : σ₀ ≤ 1) (q : ℕ) (z : ℂ)
    (hz : σ₀ ≤ z.re) (n : ℕ) : ‖gqTerm q z n‖ ≤ 8 * (n : ℝ) ^ (-1 - σ₀) := by
  unfold gqTerm
  split_ifs with h
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h.1.one_le
    by_cases hz1 : z.re ≤ 1
    · refine (norm_Fp_sub_one_le n h.1 z (by linarith) hz1).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    · refine (mt_norm_Fp_sub_one_le n h.1 z (by linarith)).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  · rw [norm_zero]; positivity

theorem mt_Gq_bound (σ₀ : ℝ) (h0 : 0 < σ₀) (h1 : σ₀ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (z : ℂ), σ₀ ≤ z.re → ‖Gq q z‖ ≤ C := by
  have hsum : Summable (fun n : ℕ => 8 * (n : ℝ) ^ (-1 - σ₀)) :=
    (Real.summable_nat_rpow.mpr (by linarith)).mul_left 8
  refine ⟨Real.exp (∑' n : ℕ, 8 * (n : ℝ) ^ (-1 - σ₀)), Real.exp_pos _, ?_⟩
  intro q z hz
  have hle := mt_norm_gqTerm_le' σ₀ h0 h1 q z hz
  have hs : Summable (fun n => ‖gqTerm q z n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hsum
  rw [Gq_eq_tprod]
  exact (norm_tprod_one_add_le _ hs).trans (Real.exp_le_exp.mpr (hs.tsum_le_tsum hle hsum))

theorem mt_gqTerm_diff (q n : ℕ) : Differentiable ℂ (fun z => gqTerm q z n) := by
  unfold gqTerm
  split_ifs with h
  · have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast h.1.ne_zero
    intro z
    unfold Fp
    have hc : DifferentiableAt ℂ (fun z : ℂ => (n : ℂ) ^ (-1 - z)) z :=
      (differentiableAt_const _ |>.sub differentiableAt_id).const_cpow (Or.inl hn0)
    exact ((((differentiableAt_const _).add hc).div_const _).sub (differentiableAt_const _))
  · exact differentiable_const _

theorem mt_Gq_diff (q : ℕ) {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ (Gq q) z := by
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀ : ℝ, σ₀ = min (z.re / 2) (1 / 2) := ⟨_, rfl⟩
  have hσ0 : 0 < σ₀ := by rw [hσ₀]; exact lt_min (by linarith) (by norm_num)
  have hσ1 : σ₀ ≤ 1 := by rw [hσ₀]; exact (min_le_right _ _).trans (by norm_num)
  have hσz : σ₀ < z.re := by rw [hσ₀]; exact (min_le_left _ _).trans_lt (by linarith)
  let K : Set ℂ := {w : ℂ | σ₀ < w.re}
  have hK : IsOpen K := Complex.continuous_re.isOpen_preimage _ isOpen_Ioi
  have hu : Summable (fun n : ℕ => 8 * (n : ℝ) ^ (-1 - σ₀)) :=
    (Real.summable_nat_rpow.mpr (by linarith)).mul_left 8
  have hprod := Summable.hasProdLocallyUniformlyOn_nat_one_add hK hu
    (f := fun n w => gqTerm q w n)
    (Eventually.of_forall fun n w hw => mt_norm_gqTerm_le' σ₀ hσ0 hσ1 q w (le_of_lt hw) n)
    (fun n => (mt_gqTerm_diff q n).continuous.continuousOn)
  have hd := hprod.differentiableOn (Eventually.of_forall fun s => by
    simpa [Finset.prod_fn] using
      DifferentiableOn.finsetProd (u := s) (s := K)
        (f := fun i w => 1 + gqTerm q w i)
        (fun i _ => ((differentiable_const 1).add (mt_gqTerm_diff q i)).differentiableOn)) hK
  have he : Gq q = fun w => ∏' n, (1 + gqTerm q w n) := funext (Gq_eq_tprod q)
  rw [he]
  exact hd.differentiableAt (hK.mem_nhds hσz)

/-- `(z-1)` times the integrand of `Iq` (with `ζ` replaced by the entire `Z1`). -/
noncomputable def mtPhi (q N : ℕ) (z : ℂ) : ℂ :=
  (N : ℂ) ^ z * (q : ℂ) ^ (-z) * qfac q * Z1 z * Gq q z *
    (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (z - 1))) * mellin wt (1 + z)

theorem mtPhi_diff (q N : ℕ) (hq : 0 < q) (hN : 0 < N) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (mtPhi q N) z := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  unfold mtPhi
  have h1 : DifferentiableAt ℂ (fun z : ℂ => (N : ℂ) ^ z) z :=
    differentiableAt_id.const_cpow (Or.inl hN0)
  have h2 : DifferentiableAt ℂ (fun z : ℂ => (q : ℂ) ^ (-z)) z :=
    differentiableAt_id.neg.const_cpow (Or.inl hq0)
  have h3 : DifferentiableAt ℂ Z1 z := differentiable_Z1 z
  have h4 := mt_Gq_diff q hz
  have h5 : DifferentiableAt ℂ (fun z : ℂ => ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (z - 1))) z := by
    have : Differentiable ℂ (fun z : ℂ => ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (z - 1))) := by
      apply Differentiable.fun_finsetProd
      intro p hp
      have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
      intro w
      exact (differentiableAt_const _).sub
        ((differentiableAt_id.sub_const 1).const_cpow (Or.inl hp0))
    exact this z
  have h6 : DifferentiableAt ℂ (fun z : ℂ => mellin wt (1 + z)) z := by
    have hm := mt_mellin_wt_diff (s := 1 + z) (by simp; linarith)
    exact hm.comp z ((differentiableAt_const 1).add differentiableAt_id)
  exact ((((((h1.mul h2).mul (differentiableAt_const _)).mul h3).mul h4).mul h5).mul h6)

theorem mtPhi_bound (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 16) (q N : ℕ) (hq : 0 < q) (hN : 0 < N) :
    ∃ C : ℝ, ∀ z : ℂ, 2 * η ≤ z.re → z.re ≤ 3 → ‖mtPhi q N z‖ ≤ C / (1 + |z.im|) := by
  obtain ⟨K, hK, hGE⟩ := mt_GE_bound (1 + 2 * η) 4 (by linarith)
  obtain ⟨CG, hCG, hGq⟩ := mt_Gq_bound (2 * η) (by linarith) (by linarith)
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ∏ p ∈ q.primeFactors, (1 + (p : ℝ) ^ (2 : ℝ)) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hP]; exact Finset.prod_nonneg (fun p _ => by positivity)
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (N : ℝ) ^ (3 : ℝ) * ‖qfac q‖ * (1 + 1 / (2 * η)) * CG * P * K * 25 :=
    ⟨_, rfl⟩
  refine ⟨A, fun z hz1 hz2 => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have ht := abs_nonneg z.im
  have e1 : ‖(N : ℂ) ^ z‖ ≤ (N : ℝ) ^ (3 : ℝ) := by
    rw [Complex.norm_natCast_cpow_of_pos hN]
    exact Real.rpow_le_rpow_of_exponent_le hN1 hz2
  have e2 : ‖(q : ℂ) ^ (-z)‖ ≤ 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hq]
    apply Real.rpow_le_one_of_one_le_of_nonpos hq1
    simp; linarith
  have e3 := mt_Z1_bound (2 * η) (by linarith) z hz1 (by linarith)
  have e4 := hGq q z hz1
  have e5 : ‖∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (z - 1))‖ ≤ P := by
    rw [hP, norm_prod]
    apply Finset.prod_le_prod₀ (fun p _ => norm_nonneg _)
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_le
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, Complex.norm_natCast_cpow_of_pos hpp.pos]
    have : (p : ℝ) ^ ((z - 1).re) ≤ (p : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hp1 (by simp; linarith)
    linarith
  have e6 : ‖mellin wt (1 + z)‖ ≤ K / (1 + |z.im|) ^ 4 := by
    rw [mt_mellin_wt (by simp; linarith)]
    have h := hGE (1 + z) (by simp; linarith) (by simp; linarith)
    simpa using h
  have hpos : (0 : ℝ) < 1 + |z.im| := by linarith
  have hfin : (5 + |z.im|) ^ 2 / (1 + |z.im|) ^ 4 ≤ 25 / (1 + |z.im|) := by
    rw [div_le_div_iff₀ (by positivity) hpos]
    have h5 : (5 + |z.im|) ^ 2 ≤ 25 * (1 + |z.im|) ^ 2 := by nlinarith
    have h6 : (1 : ℝ) ≤ (1 + |z.im|) := by linarith
    nlinarith [pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1) h6 3,
      mul_le_mul_of_nonneg_right h5 hpos.le]
  unfold mtPhi
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul]
  calc ‖(N : ℂ) ^ z‖ * ‖(q : ℂ) ^ (-z)‖ * ‖qfac q‖ * ‖Z1 z‖ * ‖Gq q z‖ *
        ‖∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (z - 1))‖ * ‖mellin wt (1 + z)‖
      ≤ (N : ℝ) ^ (3 : ℝ) * 1 * ‖qfac q‖ * ((1 + 1 / (2 * η)) * (5 + |z.im|) ^ 2) * CG * P *
          (K / (1 + |z.im|) ^ 4) := by gcongr
    _ = (N : ℝ) ^ (3 : ℝ) * ‖qfac q‖ * (1 + 1 / (2 * η)) * CG * P * K *
          ((5 + |z.im|) ^ 2 / (1 + |z.im|) ^ 4) := by ring
    _ ≤ (N : ℝ) ^ (3 : ℝ) * ‖qfac q‖ * (1 + 1 / (2 * η)) * CG * P * K *
          (25 / (1 + |z.im|)) := by gcongr
    _ = A / (1 + |z.im|) := by rw [hA]; ring

theorem mtPhi_one (q N : ℕ) (hq : 0 < q) :
    mtPhi q N 1 = if q = 1 then (N : ℂ) * Efun 2 else 0 := by
  unfold mtPhi
  split_ifs with h1
  · subst h1
    have hZ : Z1 1 = 1 := by
      unfold Z1
      simp
    have hG : Gq 1 1 = 1 := by
      unfold Gq
      have : (fun p : ℕ => if Nat.Prime p ∧ ¬ p ∣ 1 then Fp p 1 else 1) = fun _ => 1 := by
        funext p
        split_ifs with h
        · have hs := Fp_sub_one p h.1 1
          rw [show (-1 : ℂ) - 1 = -((2 : ℕ) : ℂ) by norm_num, Complex.cpow_neg,
            Complex.cpow_natCast, ← one_div, sub_self, zero_div, sub_eq_zero] at hs
          exact hs
        · rfl
      rw [this, tprod_one]
    have hM : mellin wt (1 + 1) = Efun 2 := by
      rw [mt_mellin_wt (by norm_num), show (1 : ℂ) + 1 = 2 by norm_num,
        show (2 : ℂ) = 1 + 1 by norm_num, Complex.Gamma_add_one 1 one_ne_zero, Complex.Gamma_one]
      norm_num
    rw [hZ, hG, hM]
    simp [qfac]
  · have hq2 : 1 < q := by omega
    obtain ⟨p, hp⟩ := (Nat.nonempty_primeFactors.mpr hq2)
    have h0 : ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ ((1 : ℂ) - 1)) = 0 := by
      apply Finset.prod_eq_zero hp
      simp
    rw [h0]
    ring

theorem mtPhi_div (q N : ℕ) {z : ℂ} (hz1 : z ≠ 1) (hz : -1 < z.re) :
    mtPhi q N z / (z - 1) =
      (N : ℂ) ^ z * (q : ℂ) ^ (-z) * Dq q z * (Complex.Gamma (1 + z) * Efun (1 + z)) := by
  have hne : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  unfold mtPhi Dq
  rw [Z1_of_ne_one hz1, mt_mellin_wt (by simp; linarith)]
  field_simp

end GouB2
