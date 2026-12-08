import Mathlib
import Conjectures.Goldbach.KcShiftLem142LargeSieveShortFrequency.Core

namespace KcLem166V2

open Complex KcKer

private lemma right_bound_9_8 : ∃ c : ℝ, 1 ≤ c ∧ ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (s : ℂ), 9 / 8 ≤ s.re →
      ‖logDeriv χ.LFunction s‖ ≤ c := by
  have h98 : (1 : ℝ) < (((9 / 8 : ℝ) : ℂ)).re := by simp; norm_num
  have hSL : LSeriesSummable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) ((9 / 8 : ℝ) : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt h98
  set c2 : ℝ := ∑' n : ℕ, ‖LSeries.term (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))
    ((9 / 8 : ℝ) : ℂ) n‖
  have hc2n : 0 ≤ c2 := tsum_nonneg (fun _ => norm_nonneg _)
  refine ⟨1 + c2, by linarith, ?_⟩
  intro q _ χ s hs
  have hs1 : 1 < s.re := by linarith
  have hre : (((9 / 8 : ℝ) : ℂ)).re ≤ s.re := by simpa using hs
  have heq : LSeries (fun n : ℕ => χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) s
      = -logDeriv χ.LFunction s := by
    rw [logDeriv_apply, χ.deriv_LFunction_eq_deriv_LSeries hs1, χ.LFunction_eq_LSeries hs1,
      ← neg_div]
    exact χ.LSeries_twist_vonMangoldt_eq hs1
  have hsum : LSeriesSummable (fun n : ℕ => χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) s :=
    χ.LSeriesSummable_twist_vonMangoldt hs1
  rw [← norm_neg, ← heq]
  calc ‖LSeries (fun n : ℕ => χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) s‖
      ≤ ∑' n : ℕ, ‖LSeries.term (fun n : ℕ => χ (n : ZMod q) *
          (ArithmeticFunction.vonMangoldt n : ℂ)) s n‖ := norm_tsum_le_tsum_norm hsum.norm
    _ ≤ c2 := by
        refine hsum.norm.tsum_le_tsum (fun n => ?_) hSL.norm
        calc ‖LSeries.term (fun n : ℕ => χ (n : ZMod q) *
              (ArithmeticFunction.vonMangoldt n : ℂ)) s n‖
            ≤ ‖LSeries.term (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) s n‖ := by
              apply LSeries.norm_term_le s
              rw [norm_mul]
              exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
          _ ≤ ‖LSeries.term (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))
              ((9 / 8 : ℝ) : ℂ) n‖ := LSeries.norm_term_le_of_re_le_re _ hre n
    _ ≤ 1 + c2 := by linarith

private lemma ld_sqrt_bound : ∃ A : ℝ, 1 ≤ A ∧ ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ σ t : ℝ, 7 / 8 ≤ σ → σ ≤ 9 / 8 →
        ‖logDeriv χ.LFunction ((σ : ℂ) + (t : ℂ) * I)‖ ≤
          A * (Real.log ((q : ℝ) * (2 + |t|)) + 1) ^ (1 / 2 : ℝ) := by
  obtain ⟨c, hc1, hc⟩ := right_bound_9_8
  have hη : (0 : ℝ) < 1 / 16 := by norm_num
  have hK := ldK_pos hη
  have he1 : (1 : ℝ) ≤ Real.exp (1 / 4) := Real.one_le_exp (by norm_num)
  have hAc : c * Real.exp (1 / 4) ≤ (ldK (1 / 16) + c) * Real.exp (1 / 4) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hAK : ldK (1 / 16) * Real.exp (1 / 4) ≤ (ldK (1 / 16) + c) * Real.exp (1 / 4) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hA1' : 1 ≤ (ldK (1 / 16) + c) * Real.exp (1 / 4) := by
    have : (1 : ℝ) * 1 ≤ c * Real.exp (1 / 4) := mul_le_mul hc1 he1 (by norm_num) (by linarith)
    linarith
  refine ⟨(ldK (1 / 16) + c) * Real.exp (1 / 4), hA1', ?_⟩
  intro q _ χ hχ σ t hσ1 hσ2
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hℓ0 : 0 ≤ Real.log ((q : ℝ) * (2 + |t|)) :=
    Real.log_nonneg (one_le_qt _ hq1 _ (abs_nonneg t))
  have hlu : (9 / 16 : ℝ) < 9 / 8 := by norm_num
  let F : ℂ → ℂ := fun z => logDeriv χ.LFunction (z + (t : ℂ) * I) * Complex.exp ((z - 1) ^ 2)
  have hFnorm : ∀ z : ℂ, ‖F z‖ = ‖logDeriv χ.LFunction (z + (t : ℂ) * I)‖ *
      Real.exp ((z.re - 1) ^ 2 - z.im ^ 2) := by
    intro z
    show ‖logDeriv χ.LFunction (z + (t : ℂ) * I) * Complex.exp ((z - 1) ^ 2)‖ = _
    rw [norm_mul, norm_exp_sq]
  have hd : DiffContOnCl ℂ F (HadamardThreeLines.verticalStrip (9 / 16) (9 / 8)) := by
    apply DifferentiableOn.diffContOnCl
    intro z hz
    have hzc : z ∈ HadamardThreeLines.verticalClosedStrip (9 / 16) (9 / 8) := by
      have hsub : HadamardThreeLines.verticalStrip (9 / 16) (9 / 8) ⊆
          HadamardThreeLines.verticalClosedStrip (9 / 16) (9 / 8) :=
        fun w hw => ⟨le_of_lt hw.1, le_of_lt hw.2⟩
      have hcl : IsClosed (HadamardThreeLines.verticalClosedStrip (9 / 16) (9 / 8)) :=
        isClosed_Icc.preimage Complex.continuous_re
      exact (closure_minimal hsub hcl) hz
    have hre : 1 / 2 < (z + (t : ℂ) * I).re := by
      have h0 : (z + (t : ℂ) * I).re = z.re := by simp
      rw [h0]
      have h1 : (9 / 16 : ℝ) ≤ z.re := hzc.1
      linarith
    apply DifferentiableAt.differentiableWithinAt
    have h1 : DifferentiableAt ℂ (fun z : ℂ => logDeriv χ.LFunction (z + (t : ℂ) * I)) z :=
      (logDeriv_differentiableAt q χ hχ _ hre).comp z (differentiableAt_id.add_const _)
    have h2 : DifferentiableAt ℂ (fun z : ℂ => Complex.exp ((z - 1) ^ 2)) z := by fun_prop
    exact h1.mul h2
  have hbound : ∀ z ∈ HadamardThreeLines.verticalClosedStrip (9 / 16) (9 / 8),
      ‖F z‖ ≤ (ldK (1 / 16) + c) * Real.exp (1 / 4) * (Real.log ((q : ℝ) * (2 + |t|)) + 1) := by
    intro z hz
    have hz1 : (9 / 16 : ℝ) ≤ z.re := hz.1
    have hz2 : z.re ≤ 9 / 8 := hz.2
    have hsre : (z + (t : ℂ) * I).re = z.re := by simp
    have hsim : (z + (t : ℂ) * I).im = z.im + t := by simp
    have h1 := ld_nonprincipal (1 / 16) hη q χ hχ (z + (t : ℂ) * I) (by rw [hsre]; linarith)
      (by rw [hsre]; linarith)
    rw [hsim] at h1
    rw [hFnorm]
    have h2 := damp_bound (ldK (1 / 16)) (Real.log ((q : ℝ) * (2 + |t|)))
      (Real.log ((q : ℝ) * (2 + |z.im + t|))) _ z.im _ hK.le hℓ0 h1
      (log_shift _ hq1 z.im t) (norm_nonneg _)
      (exp_sq_le z.re z.im (by linarith) (by linarith)) (Real.exp_pos _).le
    exact h2.trans (mul_le_mul_of_nonneg_right hAK (by linarith))
  have hB : BddAbove ((norm ∘ F) '' HadamardThreeLines.verticalClosedStrip (9 / 16) (9 / 8)) := by
    refine ⟨(ldK (1 / 16) + c) * Real.exp (1 / 4) * (Real.log ((q : ℝ) * (2 + |t|)) + 1), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hbound z hz
  have ha : ∀ z ∈ re ⁻¹' {(9 / 16 : ℝ)},
      ‖F z‖ ≤ (ldK (1 / 16) + c) * Real.exp (1 / 4) * (Real.log ((q : ℝ) * (2 + |t|)) + 1) := by
    intro z hz
    have hz' : z.re = 9 / 16 := hz
    exact hbound z ⟨by linarith, by linarith⟩
  have hb : ∀ z ∈ re ⁻¹' {(9 / 8 : ℝ)},
      ‖F z‖ ≤ (ldK (1 / 16) + c) * Real.exp (1 / 4) := by
    intro z hz
    have hz' : z.re = 9 / 8 := hz
    have hsre : (z + (t : ℂ) * I).re = z.re := by simp
    have h1 := hc q χ (z + (t : ℂ) * I) (by rw [hsre, hz'])
    have hexp : Real.exp ((z.re - 1) ^ 2 - z.im ^ 2) ≤ Real.exp (1 / 4) := by
      apply Real.exp_le_exp.mpr
      rw [hz']
      nlinarith [sq_nonneg z.im]
    rw [hFnorm]
    exact (mul_le_mul h1 hexp (Real.exp_pos _).le (by linarith)).trans hAc
  have hσmem : (σ : ℂ) ∈ HadamardThreeLines.verticalClosedStrip (9 / 16) (9 / 8) := by
    constructor
    · show (9 / 16 : ℝ) ≤ ((σ : ℂ)).re
      rw [Complex.ofReal_re]; linarith
    · show ((σ : ℂ)).re ≤ 9 / 8
      rw [Complex.ofReal_re]; exact hσ2
  have key := HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip' (f := F) hlu hσmem hd hB ha hb
  rw [Complex.ofReal_re] at key
  have hθ : (1 / 2 : ℝ) ≤ (σ - 9 / 16) / (9 / 8 - 9 / 16) := by
    rw [le_div_iff₀ (by norm_num)]
    linarith
  have hFσ : ‖logDeriv χ.LFunction ((σ : ℂ) + (t : ℂ) * I)‖ ≤ ‖F (σ : ℂ)‖ := by
    rw [hFnorm]
    simp only [Complex.ofReal_re, Complex.ofReal_im]
    have h1 : 1 ≤ Real.exp ((σ - 1) ^ 2 - 0 ^ 2) := Real.one_le_exp (by nlinarith [sq_nonneg (σ - 1)])
    exact le_mul_of_one_le_right (norm_nonneg _) h1
  have hfinal := hFσ.trans (key.trans (interp_final _ _ _ (1 / 2 : ℝ) hA1' (by linarith) hθ))
  simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using hfinal

private lemma tsum_nat_rpow_le (η : ℝ) (hη : 0 < η) :
    (∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) (((1 + η : ℝ) : ℂ)) n‖) ≤ 1 + 1 / η := by
  have h1η : (1 : ℝ) < (((1 + η : ℝ) : ℂ)).re := by simp; linarith
  have hS : LSeriesSummable (1 : ℕ → ℂ) (((1 + η : ℝ) : ℂ)) := LSeriesSummable_one_iff.mpr h1η
  refine Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) (fun N => ?_)
  have hterm : ∀ n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) (((1 + η : ℝ) : ℂ)) n‖ =
      if n = 0 then 0 else (n : ℝ) ^ (-(1 + η)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · simp only [LSeries.term_of_ne_zero hn.ne', Pi.one_apply, norm_div, norm_one, hn.ne', ite_false]
      rw [Complex.norm_natCast_cpow_of_pos hn, Complex.ofReal_re, one_div, Real.rpow_neg (Nat.cast_nonneg n)]
  simp_rw [hterm]
  rcases le_or_gt N 2 with hN2 | hN2
  · interval_cases N
    · simp; positivity
    · simp; positivity
    · simp [Finset.sum_range_succ]; positivity
  · have hsplit : ∑ n ∈ Finset.range N, (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(1 + η))) =
        1 + ∑ k ∈ Finset.Ico 2 N, (k : ℝ) ^ (-(1 + η)) := by
      have hrange : Finset.range N = {0, 1} ∪ Finset.Ico 2 N := by
        ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_Ico]; omega
      have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Ico 2 N) := by
        rw [Finset.disjoint_left]; intro n h1 h2
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1
        rw [Finset.mem_Ico] at h2; omega
      rw [hrange, Finset.sum_union hdisj]
      have h01 : ∑ n ∈ ({0, 1} : Finset ℕ), (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(1 + η))) = 1 := by
        simp
      have htail : ∑ n ∈ Finset.Ico 2 N, (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(1 + η))) =
          ∑ k ∈ Finset.Ico 2 N, (k : ℝ) ^ (-(1 + η)) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_Ico] at hk
        simp [show k ≠ 0 by omega]
      rw [h01, htail]
    rw [hsplit]
    have hstep : ∀ k ∈ Finset.Ico 2 N,
        (k : ℝ) ^ (-(1 + η)) ≤ ∫ x in ((k - 1 : ℕ) : ℝ)..(k : ℝ), x ^ (-(1 + η)) := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      have hk1 : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k - 1 by omega)
      have hle : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show k - 1 ≤ k by omega)
      have hlen : (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring
      have hcont : ContinuousOn (fun x : ℝ => x ^ (-(1 + η))) (Set.uIcc ((k - 1 : ℕ) : ℝ) (k : ℝ)) := by
        intro x hx
        rw [Set.uIcc_of_le hle] at hx
        exact (Real.continuousAt_rpow_const x _ (Or.inl (by linarith [hx.1]))).continuousWithinAt
      have hint : IntervalIntegrable (fun x : ℝ => x ^ (-(1 + η))) MeasureTheory.volume
          ((k - 1 : ℕ) : ℝ) (k : ℝ) := hcont.intervalIntegrable
      have hmono : ∀ x ∈ Set.Icc ((k - 1 : ℕ) : ℝ) (k : ℝ),
          (k : ℝ) ^ (-(1 + η)) ≤ x ^ (-(1 + η)) := fun x hx =>
        Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hx.2 (by linarith)
      have hle_int := intervalIntegral.integral_mono_on hle intervalIntegrable_const hint hmono
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen, one_mul] at hle_int
      exact hle_int
    have hsum_int : ∑ k ∈ Finset.Ico 2 N, (k : ℝ) ^ (-(1 + η)) ≤
        ∫ x in (1 : ℝ)..((N - 1 : ℕ) : ℝ), x ^ (-(1 + η)) := by
      calc ∑ k ∈ Finset.Ico 2 N, (k : ℝ) ^ (-(1 + η))
          ≤ ∑ k ∈ Finset.Ico 2 N, ∫ x in ((k - 1 : ℕ) : ℝ)..(k : ℝ), x ^ (-(1 + η)) :=
            Finset.sum_le_sum hstep
        _ = ∫ x in (1 : ℝ)..((N - 1 : ℕ) : ℝ), x ^ (-(1 + η)) := by
            have hshift : ∑ k ∈ Finset.Ico 2 N, ∫ x in ((k - 1 : ℕ) : ℝ)..(k : ℝ), x ^ (-(1 + η)) =
                ∑ j ∈ Finset.Ico 1 (N - 1), ∫ x in (j : ℝ)..((j + 1 : ℕ) : ℝ), x ^ (-(1 + η)) := by
              refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
              · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
              · intro k1 hk1 k2 hk2 h; rw [Finset.mem_Ico] at hk1 hk2; omega
              · intro j hj; rw [Finset.mem_Ico] at hj; exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro k hk; rw [Finset.mem_Ico] at hk
                rw [show k - 1 + 1 = k by omega]
            rw [hshift]
            have htele : ∀ m : ℕ, 1 ≤ m →
                ∑ j ∈ Finset.Ico 1 m, ∫ x in (j : ℝ)..((j + 1 : ℕ) : ℝ), x ^ (-(1 + η)) =
                  ∫ x in (1 : ℝ)..(m : ℝ), x ^ (-(1 + η)) := by
              intro m hm
              induction m, hm using Nat.le_induction with
              | base => simp
              | succ m hm ih =>
                rw [Finset.sum_Ico_succ_top hm, ih]
                have hint1 : IntervalIntegrable (fun x : ℝ => x ^ (-(1 + η)))
                    MeasureTheory.volume (1 : ℝ) (m : ℝ) := by
                  have hle : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
                  refine ContinuousOn.intervalIntegrable ?_
                  intro x hx; rw [Set.uIcc_of_le hle] at hx
                  exact (Real.continuousAt_rpow_const x _ (Or.inl (by linarith [hx.1]))).continuousWithinAt
                have hint2 : IntervalIntegrable (fun x : ℝ => x ^ (-(1 + η)))
                    MeasureTheory.volume (m : ℝ) ((m + 1 : ℕ) : ℝ) := by
                  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
                  have hle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
                  refine ContinuousOn.intervalIntegrable ?_
                  intro x hx; rw [Set.uIcc_of_le hle] at hx
                  exact (Real.continuousAt_rpow_const x _ (Or.inl (by linarith [hx.1]))).continuousWithinAt
                exact intervalIntegral.integral_add_adjacent_intervals hint1 hint2
            exact htele (N - 1) (by omega)
    have hval : ∫ x in (1 : ℝ)..((N - 1 : ℕ) : ℝ), x ^ (-(1 + η)) ≤ 1 / η := by
      have hN1 : (1 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N - 1 by omega)
      have h0not : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) ((N - 1 : ℕ) : ℝ) := by
        rw [Set.uIcc_of_le hN1, Set.mem_Icc]; intro h; linarith
      rw [integral_rpow (Or.inr ⟨by linarith, h0not⟩)]
      have hexp : -(1 + η) + 1 = -η := by ring
      rw [hexp, Real.one_rpow]
      have hpos : 0 ≤ (((N - 1 : ℕ) : ℝ) ^ (-η)) := Real.rpow_nonneg (by linarith) _
      rw [show ((((N - 1 : ℕ) : ℝ) ^ (-η)) - 1) / (-η) = (1 - (((N - 1 : ℕ) : ℝ) ^ (-η))) / η by
        field_simp; ring]
      exact div_le_div_of_nonneg_right (by linarith) hη.le
    linarith

private lemma inv_L_right_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (η t : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ‖(χ.LFunction (((1 + η : ℝ) : ℂ) + (t : ℂ) * I))⁻¹‖ ≤ 2 / η := by
  set s : ℂ := ((1 + η : ℝ) : ℂ) + (t : ℂ) * I
  have hsre : s.re = 1 + η := by simp [s]
  have hs1 : 1 < s.re := by linarith
  let f : ℕ → ℂ := fun n => (ArithmeticFunction.moebius n : ℂ) * χ (n : ZMod q)
  let g : ℕ → ℂ := fun n => χ (n : ZMod q)
  have hf_sum : LSeriesSummable f s := by
    have h1 : LSeriesSummable (1 : ℕ → ℂ) s := LSeriesSummable_one_iff.mpr hs1
    refine Summable.of_norm_bounded h1.norm fun n => ?_
    apply LSeries.norm_term_le s
    show ‖(ArithmeticFunction.moebius n : ℂ) * χ (n : ZMod q)‖ ≤ ‖(1 : ℕ → ℂ) n‖
    rw [Pi.one_apply, norm_one, norm_mul]
    have hμ : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
      have h1' : |(ArithmeticFunction.moebius n : ℤ)| ≤ 1 :=
        ArithmeticFunction.abs_moebius_le_one
      rw [Complex.norm_intCast]
      exact_mod_cast h1'
    have hχ : ‖χ (n : ZMod q)‖ ≤ 1 := χ.norm_le_one _
    nlinarith [norm_nonneg (ArithmeticFunction.moebius n : ℂ), norm_nonneg (χ (n : ZMod q))]
  have hg_sum : LSeriesSummable g s := (DirichletCharacter.LSeriesSummable_iff (NeZero.ne q) χ).mpr hs1
  have hmul : LSeries f s * LSeries g s = 1 := by
    rw [← LSeries_convolution' hf_sum hg_sum]
    have hconv : LSeries.convolution f g = fun n => if n = 1 then (1 : ℂ) else 0 := by
      funext n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [LSeries.convolution]
      · rw [LSeries.convolution_def]
        dsimp only
        have hterm : ∑ p ∈ n.divisorsAntidiagonal, f p.1 * g p.2 =
            χ (n : ZMod q) * ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℂ) := by
          rw [Finset.mul_sum]
          rw [← Nat.sum_divisorsAntidiagonal (fun d _ => χ (n : ZMod q) * (ArithmeticFunction.moebius d : ℂ))]
          refine Finset.sum_congr rfl fun p hp => ?_
          have hmul_p : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
          dsimp only [f, g]
          have hχm : χ (p.1 : ZMod q) * χ (p.2 : ZMod q) = χ (n : ZMod q) := by
            rw [← map_mul, ← Nat.cast_mul, hmul_p]
          calc (ArithmeticFunction.moebius p.1 : ℂ) * χ (p.1 : ZMod q) * χ (p.2 : ZMod q)
              = (ArithmeticFunction.moebius p.1 : ℂ) * (χ (p.1 : ZMod q) * χ (p.2 : ZMod q)) := by ring
            _ = (ArithmeticFunction.moebius p.1 : ℂ) * χ (n : ZMod q) := by rw [hχm]
            _ = χ (n : ZMod q) * (ArithmeticFunction.moebius p.1 : ℂ) := by ring
        rw [hterm]
        have hμsum : (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℂ)) =
            if n = 1 then 1 else 0 := by
          have hz : (∑ d ∈ n.divisors, ArithmeticFunction.moebius d) = if n = 1 then 1 else 0 := by
            have hval := congrArg (fun (a : ArithmeticFunction ℤ) => a n)
              ArithmeticFunction.moebius_mul_coe_zeta
            rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at hval
            have hda : (∑ x ∈ n.divisorsAntidiagonal,
                ArithmeticFunction.moebius x.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2) =
                ∑ d ∈ n.divisors, ArithmeticFunction.moebius d := by
              rw [← Nat.sum_divisorsAntidiagonal (fun d _ => ArithmeticFunction.moebius d)]
              refine Finset.sum_congr rfl fun x hx => ?_
              have hx2 : x.2 ≠ 0 := (Nat.mem_divisorsAntidiagonal.mp hx).2 |> fun h0 =>
                right_ne_zero_of_mul (by rw [(Nat.mem_divisorsAntidiagonal.mp hx).1]; exact h0)
              simp [ArithmeticFunction.zeta_apply, hx2]
            rw [hda] at hval
            exact hval
          have hcast := congrArg (Int.cast : ℤ → ℂ) hz
          rw [Int.cast_sum] at hcast
          rw [hcast]
          split_ifs <;> simp
        rw [hμsum]
        split_ifs with h1
        · subst h1; simp
        · simp
    rw [hconv]
    unfold LSeries
    rw [tsum_eq_single 1]
    · simp [LSeries.term]
    · intro b hb; simp [LSeries.term, hb]
  have hLg : χ.LFunction s = LSeries g s := χ.LFunction_eq_LSeries hs1
  have hinv : (χ.LFunction s)⁻¹ = LSeries f s := by
    rw [hLg]
    exact inv_eq_of_mul_eq_one_left hmul
  rw [hinv]
  have hle : ‖LSeries f s‖ ≤ ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) (((1 + η : ℝ) : ℂ)) n‖ := by
    have h1S : LSeriesSummable (1 : ℕ → ℂ) (((1 + η : ℝ) : ℂ)) :=
      LSeriesSummable_one_iff.mpr (by simp; linarith)
    calc ‖LSeries f s‖ ≤ ∑' n : ℕ, ‖LSeries.term f s n‖ := norm_tsum_le_tsum_norm hf_sum.norm
      _ ≤ ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) (((1 + η : ℝ) : ℂ)) n‖ := by
          refine hf_sum.norm.tsum_le_tsum (fun n => ?_) h1S.norm
          calc ‖LSeries.term f s n‖ ≤ ‖LSeries.term (1 : ℕ → ℂ) s n‖ := by
                apply LSeries.norm_term_le s
                rw [Pi.one_apply, norm_one]
                dsimp only [f]
                rw [norm_mul]
                have hμ : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
                  have h1' : |(ArithmeticFunction.moebius n : ℤ)| ≤ 1 :=
                    ArithmeticFunction.abs_moebius_le_one
                  rw [Complex.norm_intCast]
                  exact_mod_cast h1'
                nlinarith [norm_nonneg (ArithmeticFunction.moebius n : ℂ), χ.norm_le_one (n : ZMod q),
                  norm_nonneg (χ (n : ZMod q))]
            _ ≤ ‖LSeries.term (1 : ℕ → ℂ) (((1 + η : ℝ) : ℂ)) n‖ :=
                LSeries.norm_term_le_of_re_le_re _ (by simp [hsre]) n
  have ht := tsum_nat_rpow_le η hη0
  have h1le : (1 : ℝ) ≤ 1 / η := by rw [le_div_iff₀ hη0]; linarith
  have h2eq : (2 : ℝ) / η = 1 / η + 1 / η := by ring
  linarith

private lemma inv_horizontal_gronwall (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (c K η σ t : ℝ) (hσ : 1 / 2 < σ) (hσ_le : σ ≤ 1 + η)
    (hc : ‖(χ.LFunction (((1 + η : ℝ) : ℂ) + (t : ℂ) * I))⁻¹‖ ≤ c)
    (hK : ∀ y : ℝ, 0 ≤ y → y ≤ 1 + η - σ →
      ‖logDeriv χ.LFunction (((1 + η - y : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ K) :
    ‖(χ.LFunction ((σ : ℂ) + (t : ℂ) * I))⁻¹‖ ≤ c * Real.exp (K * (1 + η - σ)) := by
  let p : ℝ → ℂ := fun y => ((1 + η - y : ℝ) : ℂ) + (t : ℂ) * I
  let g : ℝ → ℂ := fun y => (χ.LFunction (p y))⁻¹
  have hp_re : ∀ y, (p y).re = 1 + η - y := fun y => by simp [p]
  have hp_deriv : ∀ y, HasDerivAt p ((-1 : ℝ) : ℂ) y := by
    intro y
    have h1 : HasDerivAt (fun x : ℝ => (1 + η : ℝ) - x) (-1 : ℝ) y :=
      (hasDerivAt_id y).const_sub (1 + η)
    have h2 : HasDerivAt (fun x : ℝ => ((1 + η - x : ℝ) : ℂ)) ((-1 : ℝ) : ℂ) y :=
      h1.ofReal_comp
    simpa [p] using h2.add_const ((t : ℂ) * I)
  have hL : Differentiable ℂ χ.LFunction := χ.differentiable_LFunction hχ
  have hder : ∀ y ∈ Set.Icc (0 : ℝ) (1 + η - σ),
      HasDerivAt g (logDeriv χ.LFunction (p y) * g y) y := by
    intro y hy
    have hre : 1 / 2 < (p y).re := by rw [hp_re]; linarith [hy.2]
    have hne : χ.LFunction (p y) ≠ 0 := L_ne_zero q χ hχ (p y) hre
    have h1 : HasDerivAt (χ.LFunction ∘ p) (((-1 : ℝ) : ℂ) * deriv χ.LFunction (p y)) y := by
      have hout : HasDerivAt χ.LFunction (deriv χ.LFunction (p y)) (p y) := (hL _).hasDerivAt
      simpa [smul_eq_mul] using HasDerivAt.scomp (h := p) (g₁ := χ.LFunction) y hout (hp_deriv y)
    have h2 : HasDerivAt g
        (-(((-1 : ℝ) : ℂ) * deriv χ.LFunction (p y)) / χ.LFunction (p y) ^ 2) y :=
      h1.inv hne
    have heq : -(((-1 : ℝ) : ℂ) * deriv χ.LFunction (p y)) / χ.LFunction (p y) ^ 2 =
        logDeriv χ.LFunction (p y) * g y := by
      simp only [g, logDeriv_apply, Complex.ofReal_neg, Complex.ofReal_one]
      field_simp [hne]
    rwa [heq] at h2
  have hcont : ContinuousOn g (Set.Icc 0 (1 + η - σ)) :=
    fun y hy => (hder y hy).continuousAt.continuousWithinAt
  have ha : ‖g 0‖ ≤ c := by
    simpa [g, p] using hc
  have hbd : ∀ y ∈ Set.Ico (0 : ℝ) (1 + η - σ),
      ‖logDeriv χ.LFunction (p y) * g y‖ ≤ K * ‖g y‖ + 0 := by
    intro y hy
    rw [add_zero, norm_mul]
    exact mul_le_mul_of_nonneg_right (hK y hy.1 hy.2.le) (norm_nonneg _)
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le (f := g)
    (f' := fun y => logDeriv χ.LFunction (p y) * g y) (δ := c) (K := K) (ε := 0)
    (a := 0) (b := 1 + η - σ) hcont (fun y hy => (hder y ⟨hy.1, hy.2.le⟩).hasDerivWithinAt)
    ha hbd (1 + η - σ) ⟨by linarith, le_refl _⟩
  rw [gronwallBound_ε0, sub_zero] at hgron
  simpa [g, p] using hgron

theorem core : (∃ CR : ℝ, 1 ≤ CR ∧ ∀ q : ℕ, 1 < q → ∀ [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
  ∀ (η v H₀ : ℝ), 0 < η → η ≤ v → v ≤ 1 / 8 → max 4 (Real.log (q : ℝ)) ≤ H₀ →
    (∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → ρ.re ≤ 1 - 2 * v ∨ H₀ < |ρ.im|) →
    ∀ (σ t : ℝ), 1 - η ≤ σ → σ ≤ 1 + η → |t| ≤ H₀ / 2 →
      ‖(DirichletCharacter.LFunction χ ((σ : ℂ) + (t : ℂ) * Complex.I))⁻¹‖ ≤
        CR / η * Real.exp (3 * η ^ 2 * Real.log ((q : ℝ) * (|t| + 3)) / v)) := by
  obtain ⟨A, hA1, hA⟩ := ld_sqrt_bound
  refine ⟨max 1 (2 * Real.exp (A ^ 2 / 12)), le_max_left _ _, ?_⟩
  intro q hq1 _ χ hprim η v H₀ hη0 hηv hv18 _ _ σ t hσlo hσhi _
  have hχ : χ ≠ 1 := by
    intro h1
    have hc : χ.conductor = q := hprim
    rw [h1, DirichletCharacter.conductor_one] at hc
    omega
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  set X : ℝ := Real.log ((q : ℝ) * (|t| + 3))
  have hX1 : 1 ≤ X := by
    have h6 : Real.exp 1 ≤ (q : ℝ) * (|t| + 3) := by
      have he : Real.exp 1 < 3 := Real.exp_one_lt_three
      nlinarith [abs_nonneg t]
    rw [show X = Real.log ((q : ℝ) * (|t| + 3)) from rfl, Real.le_log_iff_exp_le (by positivity)]
    exact h6
  have hXpos : 0 < X := by linarith
  have hlog2 : Real.log ((q : ℝ) * (2 + |t|)) + 1 ≤ 2 * X := by
    have hle : Real.log ((q : ℝ) * (2 + |t|)) ≤ X :=
      Real.log_le_log (by positivity) (by nlinarith [abs_nonneg t])
    linarith
  let K : ℝ := A * (2 * X) ^ (1 / 2 : ℝ)
  have hK_all : ∀ y : ℝ, 0 ≤ y → y ≤ 1 + η - σ →
      ‖logDeriv χ.LFunction (((1 + η - y : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ K := by
    intro y hy1 hy2
    have h1 := hA q χ hχ (1 + η - y) t (by linarith) (by linarith)
    have h2 : (Real.log ((q : ℝ) * (2 + |t|)) + 1) ^ (1 / 2 : ℝ) ≤ (2 * X) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by
        have := Real.log_nonneg (one_le_qt (q : ℝ) (by linarith) |t| (abs_nonneg t))
        linarith) hlog2 (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith))
  have hright : ‖(χ.LFunction (((1 + η : ℝ) : ℂ) + (t : ℂ) * I))⁻¹‖ ≤ 2 / η :=
    inv_L_right_bound χ η t hη0 (by linarith)
  have hgron := inv_horizontal_gronwall q χ hχ (2 / η) K η σ t (by linarith) hσhi hright hK_all
  have hK_exp : K * (1 + η - σ) ≤ A ^ 2 / 12 + 3 * η ^ 2 * X / v := by
    have hlen : 1 + η - σ ≤ 2 * η := by linarith
    have hK0 : 0 ≤ K := by dsimp only [K]; positivity
    have h1 : K * (1 + η - σ) ≤ 2 * η * K := by nlinarith
    have hsq : ((2 * X) ^ (1 / 2 : ℝ)) ^ 2 = 2 * X := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have hamgm : 2 * η * K ≤ A ^ 2 / 12 + 24 * η ^ 2 * X := by
      dsimp only [K]
      have h0 : 0 ≤ (A / (2 * Real.sqrt 3) - (2 * Real.sqrt 3) * η * (2 * X) ^ (1 / 2 : ℝ)) ^ 2 :=
        sq_nonneg _
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hne3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hexp : (A / (2 * Real.sqrt 3) - (2 * Real.sqrt 3) * η * (2 * X) ^ (1 / 2 : ℝ)) ^ 2 =
          A ^ 2 / 12 - 2 * η * (A * (2 * X) ^ (1 / 2 : ℝ)) + 24 * η ^ 2 * X := by
        have h1' : (A / (2 * Real.sqrt 3)) ^ 2 = A ^ 2 / 12 := by
          rw [div_pow, mul_pow, h3]; ring
        have h2' : ((2 * Real.sqrt 3) * η * (2 * X) ^ (1 / 2 : ℝ)) ^ 2 = 24 * η ^ 2 * X := by
          calc ((2 * Real.sqrt 3) * η * (2 * X) ^ (1 / 2 : ℝ)) ^ 2
              = 4 * Real.sqrt 3 ^ 2 * η ^ 2 * ((2 * X) ^ (1 / 2 : ℝ)) ^ 2 := by ring
            _ = 4 * 3 * η ^ 2 * (2 * X) := by rw [h3, hsq]
            _ = 24 * η ^ 2 * X := by ring
        have h3' : 2 * (A / (2 * Real.sqrt 3)) * ((2 * Real.sqrt 3) * η * (2 * X) ^ (1 / 2 : ℝ)) =
            2 * η * (A * (2 * X) ^ (1 / 2 : ℝ)) := by
          field_simp [hne3]
        linarith [sub_sq (A / (2 * Real.sqrt 3)) ((2 * Real.sqrt 3) * η * (2 * X) ^ (1 / 2 : ℝ))]
      linarith
    have hv_bd : 24 * η ^ 2 * X ≤ 3 * η ^ 2 * X / v := by
      have hv0 : 0 < v := by linarith
      rw [le_div_iff₀ hv0]
      have hηX : 0 ≤ η ^ 2 * X := mul_nonneg (sq_nonneg η) hXpos.le
      nlinarith
    linarith
  calc ‖(χ.LFunction ((σ : ℂ) + (t : ℂ) * I))⁻¹‖
      ≤ (2 / η) * Real.exp (K * (1 + η - σ)) := hgron
    _ ≤ (2 / η) * Real.exp (A ^ 2 / 12 + 3 * η ^ 2 * X / v) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hK_exp) (by positivity)
    _ = (2 * Real.exp (A ^ 2 / 12)) / η * Real.exp (3 * η ^ 2 * X / v) := by
        rw [Real.exp_add]; ring
    _ ≤ max 1 (2 * Real.exp (A ^ 2 / 12)) / η * Real.exp (3 * η ^ 2 * X / v) := by
        gcongr
        exact le_max_right _ _


end KcLem166V2

theorem Conjectures.Goldbach.KcTargetLem166ReciprocalV2 : (∃ CR : ℝ, 1 ≤ CR ∧ ∀ q : ℕ, 1 < q → ∀ [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
  ∀ (η v H₀ : ℝ), 0 < η → η ≤ v → v ≤ 1 / 8 → max 4 (Real.log (q : ℝ)) ≤ H₀ →
    (∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → ρ.re ≤ 1 - 2 * v ∨ H₀ < |ρ.im|) →
    ∀ (σ t : ℝ), 1 - η ≤ σ → σ ≤ 1 + η → |t| ≤ H₀ / 2 →
      ‖(DirichletCharacter.LFunction χ ((σ : ℂ) + (t : ℂ) * Complex.I))⁻¹‖ ≤
        CR / η * Real.exp (3 * η ^ 2 * Real.log ((q : ℝ) * (|t| + 3)) / v)) :=
  KcLem166V2.core
