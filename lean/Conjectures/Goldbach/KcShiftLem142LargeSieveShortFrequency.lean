import Mathlib
import Conjectures.Goldbach.KcShiftLem142LargeSieveShortFrequency.Asm

/-!
Lemma 14.2 of Karalis and Cleveland: a large sieve inequality for few pairs of a character and a
frequency, with the frequencies in a short window.  The proof is the Schur test with a smooth
majorant of the dyadic range; the kernel is a smooth twisted character sum, bounded through the
generalized Riemann hypothesis (a theorem in the pinned library) by a contour shift to the line
Re s = 3/4.
-/

namespace KcKer

open Complex MeasureTheory

/-- The numerical step: the bound for the row sums is at most 15 M log x. -/
theorem final_numeric (C A₀ : ℝ) (hC : 0 < C) (hA₀ : 0 < A₀) : ∃ x₀ : ℝ, 3 ≤ x₀ ∧
    ∀ x : ℝ, x₀ ≤ x → ∀ M : ℝ, x ^ (39 / 100 : ℝ) ≤ M → M ≤ x →
      3 ≤ M ∧ ∀ Q V : ℝ, 0 ≤ Q → Q ≤ x ^ (1 + 1 / 1000 : ℝ) → 0 ≤ V → V ≤ x ^ (1 / 1000 : ℝ) →
        A₀ * Real.exp (Real.log (2 * M) + 1) * (2 * Real.pi) +
          C * A₀ * Real.exp (3 / 4 * (Real.log (2 * M) + 1)) * Q ^ (1 / 1000 : ℝ) * V ≤
          15 * M * Real.log x := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 6 * C * A₀ + 1 := ⟨_, rfl⟩
  have hCA0 : 0 < C * A₀ := mul_pos hC hA₀
  have hB1 : 1 ≤ B := by rw [hB]; linarith
  refine ⟨max (max 3 ((3 : ℝ) ^ ((100 : ℝ) / 39)))
    (max (Real.exp (38 * A₀ + 1)) (B ^ ((2000 : ℝ) / 189))),
    le_trans (le_max_left _ _) (le_max_left _ _), ?_⟩
  intro x hx M hMl hMu
  have hx3 : 3 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx33 : (3 : ℝ) ^ ((100 : ℝ) / 39) ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxe : Real.exp (38 * A₀ + 1) ≤ x :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxB : B ^ ((2000 : ℝ) / 189) ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hM3 : 3 ≤ M := by
    have h1 : ((3 : ℝ) ^ ((100 : ℝ) / 39)) ^ (39 / 100 : ℝ) ≤ x ^ (39 / 100 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hx33 (by norm_num)
    rw [← Real.rpow_mul (by norm_num)] at h1
    norm_num at h1
    linarith
  refine ⟨hM3, ?_⟩
  intro Q V hQ0 hQ hV0 hV
  have hM0 : 0 < M := by linarith
  have hlogx : 38 * A₀ + 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hxe
  have hBx : B ≤ x ^ (189 / 2000 : ℝ) := by
    have h1 : (B ^ ((2000 : ℝ) / 189)) ^ (189 / 2000 : ℝ) ≤ x ^ (189 / 2000 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hxB (by norm_num)
    rw [← Real.rpow_mul (by linarith)] at h1
    norm_num at h1
    exact h1
  have he : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9
    linarith
  have h2M : 0 < 2 * M := by linarith
  have hexp1 : Real.exp (Real.log (2 * M) + 1) ≤ 6 * M := by
    rw [Real.exp_add, Real.exp_log h2M]
    nlinarith [Real.exp_pos 1]
  have hM34 : 0 < M ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hM0 _
  have hexp2 : Real.exp (3 / 4 * (Real.log (2 * M) + 1)) ≤ 6 * M ^ (3 / 4 : ℝ) := by
    have h1 : Real.exp (3 / 4 * (Real.log (2 * M) + 1)) =
        (2 * M) ^ (3 / 4 : ℝ) * Real.exp (3 / 4) := by
      rw [Real.rpow_def_of_pos h2M, ← Real.exp_add]
      congr 1
      ring
    have h2 : (2 * M) ^ (3 / 4 : ℝ) ≤ 2 * M ^ (3 / 4 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hM0.le]
      have h22 : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      rw [Real.rpow_one] at h22
      exact mul_le_mul_of_nonneg_right h22 hM34.le
    have h3 : Real.exp (3 / 4) ≤ 3 := le_trans (Real.exp_le_exp.mpr (by norm_num)) he
    rw [h1]
    calc (2 * M) ^ (3 / 4 : ℝ) * Real.exp (3 / 4) ≤ (2 * M ^ (3 / 4 : ℝ)) * 3 :=
          mul_le_mul h2 h3 (Real.exp_pos _).le (by positivity)
      _ = 6 * M ^ (3 / 4 : ℝ) := by ring
  have hQV : Q ^ (1 / 1000 : ℝ) * V ≤ x ^ (3 / 1000 : ℝ) := by
    have h1 : Q ^ (1 / 1000 : ℝ) ≤ (x ^ (1 + 1 / 1000 : ℝ)) ^ (1 / 1000 : ℝ) :=
      Real.rpow_le_rpow hQ0 hQ (by norm_num)
    rw [← Real.rpow_mul hx0.le] at h1
    have h2 : Q ^ (1 / 1000 : ℝ) * V ≤
        x ^ ((1 + 1 / 1000 : ℝ) * (1 / 1000)) * x ^ (1 / 1000 : ℝ) :=
      mul_le_mul h1 hV hV0 (Real.rpow_nonneg hx0.le _)
    rw [← Real.rpow_add hx0] at h2
    exact h2.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
  have hQV0 : 0 ≤ Q ^ (1 / 1000 : ℝ) * V := mul_nonneg (Real.rpow_nonneg hQ0 _) hV0
  have hx3k : 0 < x ^ (3 / 1000 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hkey : B * (M ^ (3 / 4 : ℝ) * x ^ (3 / 1000 : ℝ)) ≤ M := by
    have h1 : x ^ (3 / 1000 : ℝ) * x ^ (189 / 2000 : ℝ) = (x ^ (39 / 100 : ℝ)) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hx0, ← Real.rpow_mul hx0.le]
      norm_num
    have h2 : (x ^ (39 / 100 : ℝ)) ^ (1 / 4 : ℝ) ≤ M ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hx0.le _) hMl (by norm_num)
    have h3 : M ^ (3 / 4 : ℝ) * M ^ (1 / 4 : ℝ) = M := by
      rw [← Real.rpow_add hM0]
      norm_num
    calc B * (M ^ (3 / 4 : ℝ) * x ^ (3 / 1000 : ℝ))
        ≤ x ^ (189 / 2000 : ℝ) * (M ^ (3 / 4 : ℝ) * x ^ (3 / 1000 : ℝ)) :=
          mul_le_mul_of_nonneg_right hBx (by positivity)
      _ = M ^ (3 / 4 : ℝ) * (x ^ (3 / 1000 : ℝ) * x ^ (189 / 2000 : ℝ)) := by ring
      _ ≤ M ^ (3 / 4 : ℝ) * M ^ (1 / 4 : ℝ) := by
          rw [h1]
          exact mul_le_mul_of_nonneg_left h2 hM34.le
      _ = M := h3
  have hpi : Real.pi ≤ 3.15 := Real.pi_lt_d2.le
  have hT1 : A₀ * Real.exp (Real.log (2 * M) + 1) * (2 * Real.pi) ≤ 38 * A₀ * M := by
    have h1 : A₀ * Real.exp (Real.log (2 * M) + 1) ≤ A₀ * (6 * M) :=
      mul_le_mul_of_nonneg_left hexp1 hA₀.le
    have h2 : A₀ * Real.exp (Real.log (2 * M) + 1) * (2 * Real.pi) ≤
        A₀ * (6 * M) * (2 * 3.15) :=
      mul_le_mul h1 (by linarith) (by positivity) (by positivity)
    nlinarith [mul_pos hA₀ hM0]
  have hT2 : C * A₀ * Real.exp (3 / 4 * (Real.log (2 * M) + 1)) * Q ^ (1 / 1000 : ℝ) * V ≤ M := by
    calc C * A₀ * Real.exp (3 / 4 * (Real.log (2 * M) + 1)) * Q ^ (1 / 1000 : ℝ) * V
        = (C * A₀ * Real.exp (3 / 4 * (Real.log (2 * M) + 1))) * (Q ^ (1 / 1000 : ℝ) * V) := by
          ring
      _ ≤ (C * A₀ * (6 * M ^ (3 / 4 : ℝ))) * x ^ (3 / 1000 : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp2 hCA0.le) hQV hQV0 (by positivity)
      _ = (6 * C * A₀) * (M ^ (3 / 4 : ℝ) * x ^ (3 / 1000 : ℝ)) := by ring
      _ ≤ B * (M ^ (3 / 4 : ℝ) * x ^ (3 / 1000 : ℝ)) :=
          mul_le_mul_of_nonneg_right (by rw [hB]; linarith) (by positivity)
      _ ≤ M := hkey
  have hfin : (38 * A₀ + 1) * M ≤ 15 * M * Real.log x := by
    have h1 : (38 * A₀ + 1) * M ≤ Real.log x * M := mul_le_mul_of_nonneg_right hlogx hM0.le
    have h2 : 0 ≤ Real.log x * M := mul_nonneg (by linarith) hM0.le
    nlinarith
  linarith

end KcKer

theorem Conjectures.Goldbach.KcShiftLem142LargeSieveShortFrequency : (∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ (q : ℕ) [NeZero q], 1 ≤ q → ∀ D : ℝ, 1 ≤ D → (q : ℝ) * (D + 2) ≤ x ^ (1 + 1 / 1000 : ℝ) →
    ∀ M₂ : ℝ, x ^ (39 / 100 : ℝ) ≤ M₂ → M₂ ≤ x →
      ∀ u v : ℝ, M₂ ≤ u → u ≤ v → v ≤ 2 * M₂ →
        ∀ T₀ : ℝ, ∀ T : DirichletCharacter ℂ q → Set ℝ, (∀ ψ, MeasurableSet (T ψ)) → (∀ ψ, T ψ ⊆ Set.Icc T₀ (T₀ + D)) →
          (∑ ψ : DirichletCharacter ℂ q, MeasureTheory.volume.real (T ψ)) ≤ x ^ (1 / 1000 : ℝ) →
            ∀ b : ℕ → ℂ,
              (∑ ψ : DirichletCharacter ℂ q, ∫ τ in T ψ, ‖∑ n ∈ Finset.Ioc (Nat.floor u) (Nat.floor v), b n * ψ (n : ZMod q) * (n : ℂ) ^ (Complex.I * (τ : ℂ))‖ ^ 2) ≤
                15 * M₂ * Real.log x * ∑ n ∈ Finset.Ioc (Nat.floor u) (Nat.floor v), ‖b n‖ ^ 2) := by
  obtain ⟨C, A₀, hC, hA₀, hrow⟩ := KcKer.row_sum_bound
  obtain ⟨x₀, hx₀, hnum⟩ := KcKer.final_numeric C A₀ hC hA₀
  refine ⟨x₀, hx₀, ?_⟩
  intro x hx q _ hq1 D hD hqD M₂ hM₂l hM₂u u v hu huv hv T₀ T hTm hTs hTvol b
  obtain ⟨hM3, hnum'⟩ := hnum x hx M₂ hM₂l hM₂u
  have hM0 : 0 < M₂ := by linarith
  obtain ⟨I, hI⟩ : ∃ I : Finset ℕ, I = Finset.Ioc (Nat.floor u) (Nat.floor v) := ⟨_, rfl⟩
  rw [← hI]
  obtain ⟨J, hJ⟩ : ∃ J : Finset ℕ, J = Finset.Icc 1 (Nat.floor (6 * M₂)) := ⟨_, rfl⟩
  obtain ⟨A₁, -, hW⟩ := KcKer.Wt_props
  obtain ⟨hWs, hWsupp, ha, hab, hW0, hW1, -⟩ := hW M₂ hM3
  have hIn : ∀ n ∈ I, M₂ < (n : ℝ) ∧ (n : ℝ) ≤ 2 * M₂ := by
    intro n hn
    rw [hI, Finset.mem_Ioc] at hn
    constructor
    · have h1 : u < (n : ℝ) := (Nat.floor_lt (by linarith)).mp hn.1
      linarith
    · have h2 : (n : ℝ) ≤ v := (Nat.le_floor_iff (by linarith)).mp hn.2
      linarith
  have hIpos : ∀ n ∈ I, 0 < n := by
    intro n hn
    have h1 := (hIn n hn).1
    have h2 : (0 : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast h2
  have hIJ : I ⊆ J := by
    intro n hn
    obtain ⟨h1, h2⟩ := hIn n hn
    rw [hJ, Finset.mem_Icc]
    exact ⟨hIpos n hn, Nat.le_floor (by linarith)⟩
  have hw1 : ∀ n ∈ I, 1 ≤ KcKer.Wt M₂ (Real.log (n : ℝ)) := by
    intro n hn
    obtain ⟨h1, h2⟩ := hIn n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    rw [hW1 _ (Real.log_le_log hM0 h1.le) (Real.log_le_log hn0 h2)]
  have hJ0 : ∀ n : ℕ, n ∉ J → KcKer.Wt M₂ (Real.log (n : ℝ)) = 0 := by
    intro n hn
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hmem' := hWsupp hmem
    apply hn
    have hnpos : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · rw [h0] at hmem'
        have h3 := hmem'.1
        simp only [Nat.cast_zero, Real.log_zero] at h3
        linarith
      · exact h0
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
    have h1 : Real.exp (Real.log (n : ℝ)) ≤ Real.exp (Real.log (2 * M₂) + 1) :=
      Real.exp_le_exp.mpr hmem'.2
    rw [Real.exp_log hn0, Real.exp_add, Real.exp_log (by linarith)] at h1
    have he := Real.exp_one_lt_d9
    rw [hJ, Finset.mem_Icc]
    refine ⟨hnpos, Nat.le_floor ?_⟩
    nlinarith
  have hfin : ∀ ψ : DirichletCharacter ℂ q,
      MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (T ψ)) := fun ψ =>
    ⟨by
      rw [MeasureTheory.Measure.restrict_apply_univ]
      exact lt_of_le_of_lt (MeasureTheory.measure_mono (hTs ψ)) measure_Icc_lt_top⟩
  have hV0 : 0 ≤ ∑ ψ' : DirichletCharacter ℂ q, MeasureTheory.volume.real (T ψ') :=
    Finset.sum_nonneg (fun _ _ => MeasureTheory.measureReal_nonneg)
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = A₀ * Real.exp (Real.log (2 * M₂) + 1) * (2 * Real.pi) +
      C * A₀ * Real.exp (3 / 4 * (Real.log (2 * M₂) + 1)) *
        ((q : ℝ) * (2 + D)) ^ (1 / 1000 : ℝ) *
        ∑ ψ' : DirichletCharacter ℂ q, MeasureTheory.volume.real (T ψ') := ⟨_, rfl⟩
  have hQ0 : (0 : ℝ) ≤ (q : ℝ) * (2 + D) := mul_nonneg hq0 (by linarith)
  have hK0 : 0 ≤ K := by
    rw [hK]
    have h1 : (0 : ℝ) ≤ ((q : ℝ) * (2 + D)) ^ (1 / 1000 : ℝ) := Real.rpow_nonneg hQ0 _
    positivity
  have hKle : K ≤ 15 * M₂ * Real.log x := by
    rw [hK]
    exact hnum' ((q : ℝ) * (2 + D)) _ hQ0 (by rw [add_comm 2 D]; exact hqD) hV0 hTvol
  have hS := KcKer.schur_family
    (fun ψ : DirichletCharacter ℂ q => MeasureTheory.volume.restrict (T ψ)) I J hIJ
    (fun n (ψ : DirichletCharacter ℂ q) (τ : ℝ) => KcKer.twc ψ τ n)
    (fun n ψ => KcKer.twc_measurable ψ n) (fun n ψ τ => KcKer.twc_norm_le ψ τ n)
    (fun n : ℕ => KcKer.Wt M₂ (Real.log (n : ℝ))) (fun n => hW0 _) hw1 b K hK0
    (fun ψ => MeasureTheory.ae_restrict_of_forall_mem (hTm ψ) (fun τ hτ => by
      rw [hK]
      exact hrow q M₂ hM3 D (by linarith) T₀ T hTm hTs J hJ0 ψ τ hτ))
  have hLHS : (∑ ψ : DirichletCharacter ℂ q, ∫ τ in T ψ,
      ‖∑ n ∈ I, b n * ψ (n : ZMod q) * (n : ℂ) ^ (Complex.I * (τ : ℂ))‖ ^ 2) =
      ∑ ψ : DirichletCharacter ℂ q, ∫ τ, ‖KcKer.sF I b
        (fun n (ψ : DirichletCharacter ℂ q) (τ : ℝ) => KcKer.twc ψ τ n) ψ τ‖ ^ 2
        ∂(MeasureTheory.volume.restrict (T ψ)) := by
    refine Finset.sum_congr rfl (fun ψ _ => ?_)
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun τ => ?_))
    have hsum : ∑ n ∈ I, b n * ψ (n : ZMod q) * (n : ℂ) ^ (Complex.I * (τ : ℂ)) =
        KcKer.sF I b (fun n (ψ : DirichletCharacter ℂ q) (τ : ℝ) => KcKer.twc ψ τ n) ψ τ := by
      unfold KcKer.sF
      refine Finset.sum_congr rfl (fun n hn => ?_)
      have hn0 : n ≠ 0 := (hIpos n hn).ne'
      simp only [KcKer.twc, hn0, ite_false]
      ring
    show ‖∑ n ∈ I, b n * ψ (n : ZMod q) * (n : ℂ) ^ (Complex.I * (τ : ℂ))‖ ^ 2 = _
    rw [hsum]
  rw [hLHS]
  exact hS.trans (mul_le_mul_of_nonneg_right hKle (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
