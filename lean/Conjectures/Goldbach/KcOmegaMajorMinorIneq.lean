import Mathlib

open MeasureTheory Set intervalIntegral

noncomputable section

lemma orth_int (k : ℤ) :
    (∫ x in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) =
      if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · have h2pi : (2 * Real.pi * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hc : (2 * Real.pi * Complex.I * (k : ℂ)) ≠ 0 := by
      intro h
      exact hk (Int.cast_eq_zero.mp ((mul_eq_zero.mp h).resolve_left h2pi))
    have hexp : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff]
      exact ⟨k, mul_comm (2 * Real.pi * Complex.I) (k : ℂ)⟩
    have h := integral_exp_mul_complex (a := (0 : ℝ)) (b := 1) hc
    rw [h]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.ofReal_one, mul_one]
    rw [hexp]
    simp [hk]

lemma star_exp_two_pi (n : ℤ) (x : ℝ) :
    star (Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))) =
      Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast, map_ofNat]
  ring

lemma parseval_int {f : ℤ → ℂ} (hf : (Function.support f).Finite) :
    (∫ x in (0 : ℝ)..1,
        ‖∑' n : ℤ, f n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))‖ ^ 2) =
      ∑' n : ℤ, ‖f n‖ ^ 2 := by
  set S := hf.toFinset
  have hsup : ∀ n ∉ S, f n = 0 := by
    intro n hn
    by_contra h
    exact hn (hf.mem_toFinset.mpr (Function.mem_support.mpr h))
  have hF : ∀ x : ℝ,
      (∑' n : ℤ, f n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))) =
        ∑ n ∈ S, f n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ)) := by
    intro x
    exact tsum_eq_sum (fun n hn => by simp [hsup n hn])
  have hR : (∑' n : ℤ, ‖f n‖ ^ 2) = ∑ n ∈ S, ‖f n‖ ^ 2 :=
    tsum_eq_sum (fun n hn => by simp [hsup n hn])
  rw [hR]
  simp_rw [hF]
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have hnorm : ∀ x : ℝ,
      ((‖∑ n ∈ S, f n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))‖ ^ 2 : ℝ) : ℂ) =
        (∑ n ∈ S, f n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))) *
          star (∑ m ∈ S, f m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ))) := by
    intro x
    rw [Complex.star_def, RCLike.mul_conj]
    push_cast
    rfl
  simp_rw [hnorm]
  have hexp : ∀ x : ℝ,
      (∑ n ∈ S, f n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))) *
        star (∑ m ∈ S, f m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ))) =
      ∑ p ∈ S ×ˢ S, f p.1 * star (f p.2) *
        Complex.exp (2 * Real.pi * Complex.I * ((p.1 - p.2 : ℤ) : ℂ) * (x : ℂ)) := by
    intro x
    rw [star_sum, Finset.sum_mul_sum]
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
    rw [star_mul, star_exp_two_pi]
    have hadd : Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ)) *
        Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ))) =
        Complex.exp (2 * Real.pi * Complex.I * ((n - m : ℤ) : ℂ) * (x : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc f n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ)) *
          (Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ))) * star (f m))
        = f n * star (f m) * (Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ)) *
            Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ)))) := by ring
      _ = f n * star (f m) *
            Complex.exp (2 * Real.pi * Complex.I * ((n - m : ℤ) : ℂ) * (x : ℂ)) := by rw [hadd]
  simp_rw [hexp]
  rw [intervalIntegral.integral_finsetSum]
  · rw [Finset.sum_product]
    have hterm : ∀ n ∈ S, ∀ m ∈ S,
        (∫ x in (0 : ℝ)..1, f n * star (f m) *
          Complex.exp (2 * Real.pi * Complex.I * ((n - m : ℤ) : ℂ) * (x : ℂ))) =
        f n * star (f m) * (if n - m = 0 then (1 : ℂ) else 0) := by
      intro n _ m _
      rw [intervalIntegral.integral_const_mul, orth_int]
    have hsum : (∑ n ∈ S, ∑ m ∈ S,
        (∫ x in (0 : ℝ)..1, f n * star (f m) *
          Complex.exp (2 * Real.pi * Complex.I * ((n - m : ℤ) : ℂ) * (x : ℂ)))) =
        ∑ n ∈ S, f n * star (f n) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.sum_congr rfl fun m hm => hterm n hn m hm]
      have hrewrite : (∑ m ∈ S, f n * star (f m) * (if n - m = 0 then (1 : ℂ) else 0)) =
          ∑ m ∈ S, if m = n then f n * star (f m) else 0 := by
        refine Finset.sum_congr rfl fun m _ => ?_
        have hiff : (n - m = 0) ↔ (m = n) := by omega
        by_cases h : m = n
        · simp [h]
        · simp [h, mt hiff.mp h]
      rw [hrewrite, Finset.sum_ite_eq' S n (fun m => f n * star (f m))]
      simp [hn]
    rw [hsum]
    push_cast
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Complex.star_def, RCLike.mul_conj]
    rfl
  · intro p _
    refine Continuous.intervalIntegrable ?_ _ _
    fun_prop

/-- Convolution identity: the correlation sum equals the integral of the product of the
    two Fourier sums against the twist. -/
lemma conv_int {f g : ℤ → ℂ} (hf : (Function.support f).Finite)
    (hg : (Function.support g).Finite) (N : ℤ) :
    (∑' m : ℤ, f m * g (N - m)) =
      ∫ x in (0 : ℝ)..1,
        (∑' n : ℤ, f n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))) *
        (∑' n : ℤ, g n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))) *
        Complex.exp (-2 * Real.pi * Complex.I * (N : ℂ) * (x : ℂ)) := by
  set Sf := hf.toFinset
  set Sg := hg.toFinset
  have hfsup : ∀ n ∉ Sf, f n = 0 := by
    intro n hn; by_contra h; exact hn (hf.mem_toFinset.mpr (Function.mem_support.mpr h))
  have hgsup : ∀ n ∉ Sg, g n = 0 := by
    intro n hn; by_contra h; exact hn (hg.mem_toFinset.mpr (Function.mem_support.mpr h))
  have hL : (∑' m : ℤ, f m * g (N - m)) = ∑ m ∈ Sf, f m * g (N - m) :=
    tsum_eq_sum (fun m hm => by simp [hfsup m hm])
  have hFf : ∀ x : ℝ,
      (∑' n : ℤ, f n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))) =
        ∑ n ∈ Sf, f n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ)) := by
    intro x; exact tsum_eq_sum (fun n hn => by simp [hfsup n hn])
  have hFg : ∀ x : ℝ,
      (∑' n : ℤ, g n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))) =
        ∑ n ∈ Sg, g n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ)) := by
    intro x; exact tsum_eq_sum (fun n hn => by simp [hgsup n hn])
  rw [hL]
  simp_rw [hFf, hFg]
  have hexp : ∀ x : ℝ,
      (∑ n ∈ Sf, f n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))) *
        (∑ n ∈ Sg, g n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))) *
        Complex.exp (-2 * Real.pi * Complex.I * (N : ℂ) * (x : ℂ)) =
      ∑ p ∈ Sf ×ˢ Sg, f p.1 * g p.2 *
        Complex.exp (2 * Real.pi * Complex.I * ((p.1 + p.2 - N : ℤ) : ℂ) * (x : ℂ)) := by
    intro x
    rw [Finset.sum_product, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hadd : Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (N : ℂ) * (x : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * ((n + m - N : ℤ) : ℂ) * (x : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc f n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ)) *
          (g m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ))) *
          Complex.exp (-2 * Real.pi * Complex.I * (N : ℂ) * (x : ℂ))
        = f n * g m * (Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I * (N : ℂ) * (x : ℂ))) := by ring
      _ = f n * g m *
            Complex.exp (2 * Real.pi * Complex.I * ((n + m - N : ℤ) : ℂ) * (x : ℂ)) := by rw [hadd]
  simp_rw [hexp]
  rw [intervalIntegral.integral_finsetSum]
  · rw [Finset.sum_product]
    have hterm : ∀ n ∈ Sf, ∀ m ∈ Sg,
        (∫ x in (0 : ℝ)..1, f n * g m *
          Complex.exp (2 * Real.pi * Complex.I * ((n + m - N : ℤ) : ℂ) * (x : ℂ))) =
        f n * g m * (if n + m - N = 0 then (1 : ℂ) else 0) := by
      intro n _ m _
      rw [intervalIntegral.integral_const_mul, orth_int]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.sum_congr rfl fun m hm => hterm n hn m hm]
    have hrewrite : (∑ m ∈ Sg, f n * g m * (if n + m - N = 0 then (1 : ℂ) else 0)) =
        ∑ m ∈ Sg, if m = N - n then f n * g m else 0 := by
      refine Finset.sum_congr rfl fun m _ => ?_
      have hiff : (n + m - N = 0) ↔ (m = N - n) := by omega
      by_cases h : m = N - n
      · simp [h]
      · simp [h, mt hiff.mp h]
    rw [hrewrite, Finset.sum_ite_eq' Sg (N - n) (fun m => f n * g m)]
    by_cases hmem : N - n ∈ Sg
    · simp [hmem]
    · simp [hmem, hgsup (N - n) hmem]
  · intro p _
    refine Continuous.intervalIntegrable ?_ _ _
    fun_prop


lemma norm_exp_two_pi (n : ℤ) (x : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))‖ = 1 := by
  have h : 2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ) =
      ((2 * Real.pi * (n : ℝ) * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma norm_exp_two_pi_neg (n : ℤ) (x : ℝ) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))‖ = 1 := by
  have h : -2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ) =
      ((-(2 * Real.pi * (n : ℝ) * x) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma fourier_sum_eq_finset {f : ℤ → ℂ} (hf : (Function.support f).Finite) (x : ℝ) :
    (∑' n : ℤ, f n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))) =
      ∑ n ∈ hf.toFinset, f n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ)) := by
  exact tsum_eq_sum (fun n hn => by
    have h0 : f n = 0 := by
      by_contra h
      exact hn (hf.mem_toFinset.mpr (Function.mem_support.mpr h))
    simp [h0])

lemma continuous_fourier_norm_sq {f : ℤ → ℂ} (hf : (Function.support f).Finite) :
    Continuous (fun x : ℝ =>
      ‖∑' n : ℤ, f n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))‖ ^ 2) := by
  simp_rw [fourier_sum_eq_finset hf]
  refine Continuous.pow ?_ 2
  refine continuous_norm.comp ?_
  fun_prop

lemma fourier_periodic {f : ℤ → ℂ} (hf : (Function.support f).Finite) :
    Function.Periodic
      (fun x : ℝ => ∑' n : ℤ, f n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))) 1 := by
  intro x
  simp_rw [fourier_sum_eq_finset hf]
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1
  have hsplit : 2 * Real.pi * Complex.I * (n : ℂ) * ((x + 1 : ℝ) : ℂ) =
      2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ) + (n : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [hsplit, Complex.exp_add]
  have hexp : Complex.exp ((n : ℂ) * (2 * Real.pi * Complex.I)) = 1 := by
    rw [Complex.exp_eq_one_iff]
    exact ⟨n, rfl⟩
  rw [hexp, mul_one]

lemma integral_Icc_le_parseval {f : ℤ → ℂ} (hf : (Function.support f).Finite) {a b : ℝ}
    (hab : b - a ≤ 1) :
    ∫ x in Set.Icc a b,
        ‖∑' n : ℤ, f n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))‖ ^ 2 ≤
      ∑' n : ℤ, ‖f n‖ ^ 2 := by
  set F : ℝ → ℝ := fun x => ‖∑' n : ℤ, f n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))‖ ^ 2
  have hcont : Continuous F := continuous_fourier_norm_sq hf
  have hb : b ≤ a + 1 := by linarith
  have hmono : ∫ x in Set.Icc a b, F x ≤ ∫ x in Set.Icc a (a + 1), F x := by
    refine MeasureTheory.setIntegral_mono_set ?_ ?_ ?_
    · exact hcont.integrableOn_Icc
    · exact Filter.Eventually.of_forall fun x => sq_nonneg _
    · refine Filter.Eventually.of_forall fun x hx => ?_
      exact ⟨hx.1, le_trans hx.2 hb⟩
  refine hmono.trans ?_
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : a ≤ a + 1)]
  have hFper : Function.Periodic F 1 := by
    intro x
    simp only [F]
    exact congrArg (fun z : ℂ => ‖z‖ ^ 2) (fourier_periodic hf x)
  have hper := hFper.intervalIntegral_add_eq a 0
  have hF2 : ∫ x in (0 : ℝ)..(0 + 1), F x = ∑' n : ℤ, ‖f n‖ ^ 2 := by
    simpa [F] using parseval_int hf
  rw [hper, hF2]


lemma continuous_fourier {f : ℤ → ℂ} (hf : (Function.support f).Finite) :
    Continuous (fun x : ℝ => ∑' n : ℤ, f n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (x : ℂ))) := by
  simp_rw [fourier_sum_eq_finset hf]
  fun_prop

theorem Conjectures.Goldbach.KcOmegaMajorMinorIneq :
    ∃ C : ℝ, 0 < C ∧ ∀ (f0 g0 : ℤ → ℂ) (M0 : Set ℝ) (H0 : ℝ) (N0 : ℤ),
      (Function.support f0).Finite → (Function.support g0).Finite → MeasurableSet M0 →
      (∀ x : ℝ, ∀ n : ℤ, x ∈ M0 ↔ x + (n:ℝ) ∈ M0) → 1 ≤ H0 →
      let Sf : ℝ → ℂ := fun ϑ => ∑' n : ℤ, f0 n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n:ℂ) * (ϑ:ℂ))
      let Sg : ℝ → ℂ := fun ϑ => ∑' n : ℤ, g0 n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n:ℂ) * (ϑ:ℂ))
      let Ups : ℝ := Real.sqrt (sSup {v : ℝ | ∃ ϑ0 : ℝ, v = MeasureTheory.integral (MeasureTheory.volume.restrict (M0ᶜ ∩ Set.Icc (ϑ0 - 1/(2*H0)) (ϑ0 + 1/(2*H0)))) (fun ϑ : ℝ => ‖Sf ϑ‖^2)})
      ∀ N : ℤ, |(N:ℝ) - (N0:ℝ)| ≤ H0 →
        ‖(∑' m : ℤ, f0 m * g0 (N - m)) - MeasureTheory.integral (MeasureTheory.volume.restrict (M0 ∩ Set.Ico 0 1)) (fun ϑ : ℝ => Sf ϑ * Sg ϑ * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (N:ℂ) * (ϑ:ℂ)))‖^2 ≤ C * H0 * Ups * Real.sqrt (∑' n : ℤ, ‖f0 n‖^2) * (∑' n : ℤ, ‖g0 n‖^2) := by
  refine ⟨2, by norm_num, ?_⟩
  intro f0 g0 M0 H0 N0 hf hg hM _hinv hH0 Sf Sg Ups N _hN
  have hH0pos : 0 < H0 := by linarith
  set A : ℝ := ∑' n : ℤ, ‖f0 n‖ ^ 2
  set B : ℝ := ∑' n : ℤ, ‖g0 n‖ ^ 2
  set S : Set ℝ := M0ᶜ ∩ Set.Ico 0 1
  set s : ℝ := sSup {v : ℝ | ∃ ϑ0 : ℝ, v = MeasureTheory.integral (MeasureTheory.volume.restrict (M0ᶜ ∩ Set.Icc (ϑ0 - 1/(2*H0)) (ϑ0 + 1/(2*H0)))) (fun ϑ : ℝ => ‖Sf ϑ‖^2)}
  have hUps : Ups = Real.sqrt s := rfl
  have hS_meas : MeasurableSet S := hM.compl.inter measurableSet_Ico
  have hS_sub : S ⊆ Set.Icc (0 : ℝ) 1 := fun x hx => ⟨hx.2.1, le_of_lt hx.2.2⟩
  have hcontSf : Continuous Sf := continuous_fourier hf
  have hcontSg : Continuous Sg := continuous_fourier hg
  have hcont_f : Continuous (fun ϑ : ℝ => ‖Sf ϑ‖ ^ 2) := continuous_fourier_norm_sq hf
  have hBdd2 : ∀ v ∈ {v : ℝ | ∃ ϑ0 : ℝ, v = MeasureTheory.integral (MeasureTheory.volume.restrict (M0ᶜ ∩ Set.Icc (ϑ0 - 1/(2*H0)) (ϑ0 + 1/(2*H0)))) (fun ϑ : ℝ => ‖Sf ϑ‖^2)}, v ≤ A := by
    rintro v ⟨ϑ0, rfl⟩
    have hsub : M0ᶜ ∩ Set.Icc (ϑ0 - 1 / (2 * H0)) (ϑ0 + 1 / (2 * H0)) ⊆
        Set.Icc (ϑ0 - 1 / (2 * H0)) (ϑ0 + 1 / (2 * H0)) := Set.inter_subset_right
    have hmono : MeasureTheory.integral (MeasureTheory.volume.restrict (M0ᶜ ∩ Set.Icc (ϑ0 - 1 / (2 * H0)) (ϑ0 + 1 / (2 * H0)))) (fun ϑ : ℝ => ‖Sf ϑ‖ ^ 2) ≤
        ∫ ϑ in Set.Icc (ϑ0 - 1 / (2 * H0)) (ϑ0 + 1 / (2 * H0)), ‖Sf ϑ‖ ^ 2 := by
      refine MeasureTheory.setIntegral_mono_set ?_ ?_ ?_
      · exact hcont_f.integrableOn_Icc
      · exact Filter.Eventually.of_forall fun ϑ => sq_nonneg _
      · exact Filter.Eventually.of_forall fun ϑ hϑ => hsub hϑ
    refine hmono.trans ?_
    exact integral_Icc_le_parseval hf (by
      have hlen : (ϑ0 + 1 / (2 * H0)) - (ϑ0 - 1 / (2 * H0)) = 1 / H0 := by ring
      rw [hlen, div_le_iff₀ hH0pos]
      linarith)
  have hBdd : BddAbove {v : ℝ | ∃ ϑ0 : ℝ, v = MeasureTheory.integral (MeasureTheory.volume.restrict (M0ᶜ ∩ Set.Icc (ϑ0 - 1/(2*H0)) (ϑ0 + 1/(2*H0)))) (fun ϑ : ℝ => ‖Sf ϑ‖^2)} := ⟨A, hBdd2⟩
  have hs_le_A : s ≤ A := csSup_le ⟨_, 0, rfl⟩ hBdd2
  have hs_nonneg : 0 ≤ s := by
    have h0 : 0 ≤ ∫ ϑ in (M0ᶜ ∩ Set.Icc (0 - 1 / (2 * H0)) (0 + 1 / (2 * H0))), ‖Sf ϑ‖ ^ 2 :=
      MeasureTheory.integral_nonneg (fun ϑ : ℝ => sq_nonneg (‖Sf ϑ‖))
    exact h0.trans (le_csSup hBdd ⟨0, rfl⟩)
  have hUps_sq : Ups ^ 2 = s := by rw [hUps, Real.sq_sqrt hs_nonneg]
  have hUps_le : Ups ≤ Real.sqrt A := by rw [hUps]; exact Real.sqrt_le_sqrt hs_le_A
  have hUps_nonneg : 0 ≤ Ups := by rw [hUps]; exact Real.sqrt_nonneg _
  have hUps_sq_le : Ups ^ 2 ≤ Ups * Real.sqrt A := by
    calc Ups ^ 2 = Ups * Ups := sq _
      _ ≤ Ups * Real.sqrt A := mul_le_mul_of_nonneg_left hUps_le hUps_nonneg
  have hB_nonneg : 0 ≤ B := by
    have hB2 : B = ∑ n ∈ hg.toFinset, ‖g0 n‖ ^ 2 := tsum_eq_sum (fun n hn => by
      have h0 : g0 n = 0 := by
        by_contra h
        exact hn (hg.mem_toFinset.mpr (Function.mem_support.mpr h))
      simp [h0])
    rw [hB2]
    exact Finset.sum_nonneg fun n _ => sq_nonneg _
  set hfun : ℝ → ℂ := fun ϑ => Sf ϑ * Sg ϑ * Complex.exp (-2 * Real.pi * Complex.I * (N : ℂ) * (ϑ : ℂ))
  have hcont_h : Continuous hfun := by
    refine Continuous.mul ?_ ?_
    · exact hcontSf.mul hcontSg
    · refine Complex.continuous_exp.comp ?_
      fun_prop
  have hdiff : (∑' m : ℤ, f0 m * g0 (N - m)) -
      MeasureTheory.integral (MeasureTheory.volume.restrict (M0 ∩ Set.Ico 0 1)) hfun = ∫ ϑ in S, hfun ϑ := by
    rw [conv_int hf hg N]
    have h1 : (∫ x in (0 : ℝ)..1, Sf x * Sg x * Complex.exp (-2 * Real.pi * Complex.I * (N : ℂ) * (x : ℂ))) =
        ∫ x in Set.Ico (0 : ℝ) 1, hfun x := by
      rw [intervalIntegral.integral_of_le (by norm_num), MeasureTheory.integral_Ico_eq_integral_Ioc]
    rw [h1]
    have hunion : (Set.Ico (0 : ℝ) 1) = (M0 ∩ Set.Ico 0 1) ∪ (M0ᶜ ∩ Set.Ico 0 1) := by
      ext x
      constructor
      · intro hx
        by_cases hxM : x ∈ M0
        · exact Or.inl ⟨hxM, hx⟩
        · exact Or.inr ⟨hxM, hx⟩
      · rintro (hx | hx)
        · exact hx.2
        · exact hx.2
    have hsplit : ∫ x in Set.Ico (0 : ℝ) 1, hfun x =
        (∫ x in (M0 ∩ Set.Ico 0 1), hfun x) + ∫ x in (M0ᶜ ∩ Set.Ico 0 1), hfun x := by
      conv_lhs => rw [hunion]
      refine MeasureTheory.setIntegral_union ?_ ?_ ?_ ?_
      · refine Set.disjoint_left.mpr fun x hx1 hx2 => ?_
        exact hx2.1 hx1.1
      · exact hM.compl.inter measurableSet_Ico
      · exact (hcont_h.integrableOn_Icc).mono_set (Set.inter_subset_right.trans Set.Ico_subset_Icc_self)
      · exact (hcont_h.integrableOn_Icc).mono_set (Set.inter_subset_right.trans Set.Ico_subset_Icc_self)
    rw [hsplit]
    ring
  have hnorm_le : ‖∫ ϑ in S, hfun ϑ‖ ≤ ∫ ϑ in S, ‖Sf ϑ‖ * ‖Sg ϑ‖ := by
    calc ‖∫ ϑ in S, hfun ϑ‖ ≤ ∫ ϑ in S, ‖hfun ϑ‖ := MeasureTheory.norm_integral_le_integral_norm _
      _ = ∫ ϑ in S, ‖Sf ϑ‖ * ‖Sg ϑ‖ := by
          refine MeasureTheory.setIntegral_congr_fun hS_meas ?_
          intro ϑ _
          simp only [hfun]
          rw [norm_mul, norm_mul, norm_exp_two_pi_neg, mul_one]
  have hCS : ∫ ϑ in S, ‖Sf ϑ‖ * ‖Sg ϑ‖ ≤
      Real.sqrt (∫ ϑ in S, ‖Sf ϑ‖ ^ 2) * Real.sqrt (∫ ϑ in Set.Icc 0 1, ‖Sg ϑ‖ ^ 2) := by
    set mu := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
    set fp : ℝ → ℝ := S.indicator (fun ϑ => ‖Sf ϑ‖)
    set gp : ℝ → ℝ := fun ϑ => ‖Sg ϑ‖
    set Mf : ℝ := ∑ n ∈ hf.toFinset, ‖f0 n‖
    set Mg : ℝ := ∑ n ∈ hg.toFinset, ‖g0 n‖
    have hMf_nonneg : 0 ≤ Mf := Finset.sum_nonneg fun n _ => norm_nonneg _
    have hSf_bound : ∀ ϑ : ℝ, ‖Sf ϑ‖ ≤ Mf := by
      intro ϑ
      have h1 : Sf ϑ = ∑ n ∈ hf.toFinset, f0 n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (ϑ : ℂ)) :=
        fourier_sum_eq_finset hf ϑ
      rw [h1]
      calc ‖∑ n ∈ hf.toFinset, f0 n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (ϑ : ℂ))‖
          ≤ ∑ n ∈ hf.toFinset, ‖f0 n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (ϑ : ℂ))‖ := norm_sum_le _ _
        _ = ∑ n ∈ hf.toFinset, ‖f0 n‖ := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [norm_mul, norm_exp_two_pi, mul_one]
        _ = Mf := rfl
    have hSg_bound : ∀ ϑ : ℝ, ‖Sg ϑ‖ ≤ Mg := by
      intro ϑ
      have h1 : Sg ϑ = ∑ n ∈ hg.toFinset, g0 n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (ϑ : ℂ)) :=
        fourier_sum_eq_finset hg ϑ
      rw [h1]
      calc ‖∑ n ∈ hg.toFinset, g0 n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (ϑ : ℂ))‖
          ≤ ∑ n ∈ hg.toFinset, ‖g0 n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (ϑ : ℂ))‖ := norm_sum_le _ _
        _ = ∑ n ∈ hg.toFinset, ‖g0 n‖ := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [norm_mul, norm_exp_two_pi, mul_one]
        _ = Mg := rfl
    have hmeas_fp : Measurable fp := (continuous_norm.comp hcontSf).measurable.indicator hS_meas
    have hmeas_gp : Measurable gp := (continuous_norm.comp hcontSg).measurable
    have hLp_fp : MeasureTheory.MemLp fp (ENNReal.ofReal 2) mu := by
      refine MeasureTheory.MemLp.of_bound hmeas_fp.aestronglyMeasurable Mf ?_
      refine Filter.Eventually.of_forall fun ϑ => ?_
      simp only [fp, Set.indicator]
      split_ifs
      · rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact hSf_bound ϑ
      · simp [hMf_nonneg]
    have hLp_gp : MeasureTheory.MemLp gp (ENNReal.ofReal 2) mu := by
      refine MeasureTheory.MemLp.of_bound hmeas_gp.aestronglyMeasurable Mg ?_
      refine Filter.Eventually.of_forall fun ϑ => ?_
      simp only [gp]
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hSg_bound ϑ
    have hCS0 := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (μ := mu) (p := 2) (q := 2)
      ⟨by norm_num, by norm_num, by norm_num⟩
      (Filter.Eventually.of_forall fun ϑ => by
        simp only [fp, Set.indicator]
        split_ifs
        · exact norm_nonneg _
        · exact le_rfl)
      (Filter.Eventually.of_forall fun ϑ => norm_nonneg _)
      hLp_fp hLp_gp
    have hfg : (∫ ϑ, fp ϑ * gp ϑ ∂mu) = ∫ ϑ in S, ‖Sf ϑ‖ * ‖Sg ϑ‖ := by
      have hind : (fun ϑ : ℝ => fp ϑ * gp ϑ) = S.indicator (fun ϑ : ℝ => ‖Sf ϑ‖ * ‖Sg ϑ‖) := by
        ext ϑ
        simp only [fp, gp, Set.indicator]
        split_ifs <;> ring
      rw [hind]
      change ∫ ϑ in Set.Icc (0 : ℝ) 1, S.indicator (fun ϑ : ℝ => ‖Sf ϑ‖ * ‖Sg ϑ‖) ϑ = _
      rw [MeasureTheory.setIntegral_indicator hS_meas]
      have hcap : Set.Icc (0 : ℝ) 1 ∩ S = S := Set.inter_eq_self_of_subset_right hS_sub
      rw [hcap]
    have hff : (∫ ϑ, fp ϑ ^ (2 : ℝ) ∂mu) = ∫ ϑ in S, ‖Sf ϑ‖ ^ 2 := by
      have hind : (fun ϑ : ℝ => fp ϑ ^ (2 : ℝ)) = S.indicator (fun ϑ : ℝ => ‖Sf ϑ‖ ^ 2) := by
        ext ϑ
        simp only [fp, Set.indicator]
        split_ifs
        · simp only [Real.rpow_two]
        · simp
      rw [hind]
      change ∫ ϑ in Set.Icc (0 : ℝ) 1, S.indicator (fun ϑ : ℝ => ‖Sf ϑ‖ ^ 2) ϑ = _
      rw [MeasureTheory.setIntegral_indicator hS_meas]
      have hcap : Set.Icc (0 : ℝ) 1 ∩ S = S := Set.inter_eq_self_of_subset_right hS_sub
      rw [hcap]
    have hgg : (∫ ϑ, gp ϑ ^ (2 : ℝ) ∂mu) = ∫ ϑ in Set.Icc (0 : ℝ) 1, ‖Sg ϑ‖ ^ 2 := by
      have hgp : (fun ϑ : ℝ => gp ϑ ^ (2 : ℝ)) = fun ϑ : ℝ => ‖Sg ϑ‖ ^ 2 := by
        ext ϑ
        simp only [gp, Real.rpow_two]
      rw [hgp]
    have hCS1 : ∫ ϑ in S, ‖Sf ϑ‖ * ‖Sg ϑ‖ ≤
        (∫ ϑ in S, ‖Sf ϑ‖ ^ 2) ^ (1 / 2 : ℝ) *
          (∫ ϑ in Set.Icc (0 : ℝ) 1, ‖Sg ϑ‖ ^ 2) ^ (1 / 2 : ℝ) := by
      rw [← hfg, ← hff, ← hgg]
      exact hCS0
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    exact hCS1
  have hP : ∫ ϑ in S, ‖Sf ϑ‖ ^ 2 ≤ (Nat.ceil H0 : ℝ) * s := by
    set n := Nat.ceil H0
    set Ij : ℕ → Set ℝ := fun j => Set.Ico ((j : ℝ) / H0) (((j + 1 : ℕ) : ℝ) / H0)
    have hcover : S = ⋃ j ∈ Finset.range n, (S ∩ Ij j) := by
      ext x
      simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_inter_iff]
      constructor
      · intro hx
        have hx0 : 0 ≤ x := hx.2.1
        have hx1 : x < 1 := hx.2.2
        refine ⟨Nat.floor (x * H0), ?_, hx, ?_⟩
        · have h1 : (Nat.floor (x * H0) : ℝ) ≤ x * H0 := Nat.floor_le (mul_nonneg hx0 (le_of_lt hH0pos))
          have h2 : x * H0 < H0 := by
            have : x * H0 < 1 * H0 := mul_lt_mul_of_pos_right hx1 hH0pos
            linarith
          have h3 : (H0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_ceil H0
          have h4 : (Nat.floor (x * H0) : ℝ) < (n : ℝ) := lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
          exact_mod_cast h4
        · simp only [Ij, Set.mem_Ico]
          refine ⟨?_, ?_⟩
          · have h1 : (Nat.floor (x * H0) : ℝ) ≤ x * H0 := Nat.floor_le (mul_nonneg hx0 (le_of_lt hH0pos))
            rw [div_le_iff₀ hH0pos]
            exact h1
          · have h1 : x * H0 < (Nat.floor (x * H0) : ℝ) + 1 := Nat.lt_floor_add_one (x * H0)
            rw [lt_div_iff₀ hH0pos]
            push_cast
            exact h1
      · rintro ⟨j, _, hx, _⟩
        exact hx
    have hP_eq : ∫ ϑ in S, ‖Sf ϑ‖ ^ 2 = ∑ j ∈ Finset.range n, ∫ ϑ in (S ∩ Ij j), ‖Sf ϑ‖ ^ 2 := by
      conv_lhs => rw [hcover]
      refine MeasureTheory.integral_biUnion_finset (Finset.range n) ?_ ?_ ?_
      · intro j _
        exact hS_meas.inter measurableSet_Ico
      · intro j _ k _ hjk
        refine Set.disjoint_left.mpr fun x hx1 hx2 => ?_
        rcases lt_or_gt_of_ne hjk with hlt | hgt
        · have hstep : (((j + 1 : ℕ) : ℝ) / H0) ≤ (k : ℝ) / H0 := by
            have : ((j + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hlt
            exact div_le_div_of_nonneg_right this (le_of_lt hH0pos)
          linarith [hx1.2.2, hx2.2.1]
        · have hstep : (((k + 1 : ℕ) : ℝ) / H0) ≤ (j : ℝ) / H0 := by
            have : ((k + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hgt
            exact div_le_div_of_nonneg_right this (le_of_lt hH0pos)
          linarith [hx2.2.2, hx1.2.1]
      · intro j _
        have hsub2 : S ∩ Ij j ⊆ Set.Icc ((j : ℝ) / H0) (((j + 1 : ℕ) : ℝ) / H0) :=
          fun ϑ hϑ => Set.Ico_subset_Icc_self hϑ.2
        exact (hcont_f.integrableOn_Icc (a := (j : ℝ) / H0) (b := ((j + 1 : ℕ) : ℝ) / H0)).mono_set hsub2
    have hterm : ∀ j ∈ Finset.range n, ∫ ϑ in (S ∩ Ij j), ‖Sf ϑ‖ ^ 2 ≤ s := by
      intro j _
      have hsub : S ∩ Ij j ⊆ M0ᶜ ∩ Set.Icc ((j : ℝ) / H0) (((j + 1 : ℕ) : ℝ) / H0) := by
        rintro ϑ ⟨hϑS, hϑI⟩
        exact ⟨hϑS.1, Set.Ico_subset_Icc_self hϑI⟩
      have hmono : ∫ ϑ in (S ∩ Ij j), ‖Sf ϑ‖ ^ 2 ≤
          ∫ ϑ in (M0ᶜ ∩ Set.Icc ((j : ℝ) / H0) (((j + 1 : ℕ) : ℝ) / H0)), ‖Sf ϑ‖ ^ 2 := by
        refine MeasureTheory.setIntegral_mono_set ?_ ?_ ?_
        · have hsub2 : M0ᶜ ∩ Set.Icc ((j : ℝ) / H0) (((j + 1 : ℕ) : ℝ) / H0) ⊆
              Set.Icc ((j : ℝ) / H0) (((j + 1 : ℕ) : ℝ) / H0) := Set.inter_subset_right
          exact (hcont_f.integrableOn_Icc (a := (j : ℝ) / H0) (b := ((j + 1 : ℕ) : ℝ) / H0)).mono_set hsub2
        · exact Filter.Eventually.of_forall fun ϑ => sq_nonneg _
        · exact Filter.Eventually.of_forall fun ϑ hϑ => hsub hϑ
      refine hmono.trans ?_
      have hset : M0ᶜ ∩ Set.Icc ((j : ℝ) / H0) (((j + 1 : ℕ) : ℝ) / H0) =
          M0ᶜ ∩ Set.Icc (((2 * (j : ℝ) + 1) / (2 * H0)) - 1 / (2 * H0))
            (((2 * (j : ℝ) + 1) / (2 * H0)) + 1 / (2 * H0)) := by
        have e1 : (j : ℝ) / H0 = ((2 * (j : ℝ) + 1) / (2 * H0)) - 1 / (2 * H0) := by
          field_simp
          ring
        have e2 : (((j + 1 : ℕ) : ℝ) / H0) = ((2 * (j : ℝ) + 1) / (2 * H0)) + 1 / (2 * H0) := by
          push_cast
          field_simp
          ring
        rw [e1, e2]
      rw [hset]
      refine le_csSup hBdd ⟨(2 * (j : ℝ) + 1) / (2 * H0), rfl⟩
    rw [hP_eq]
    calc ∑ j ∈ Finset.range n, ∫ ϑ in (S ∩ Ij j), ‖Sf ϑ‖ ^ 2
        ≤ ∑ j ∈ Finset.range n, s := Finset.sum_le_sum fun j hj => hterm j hj
      _ = (n : ℝ) * s := by simp
  have hQ : ∫ ϑ in Set.Icc (0 : ℝ) 1, ‖Sg ϑ‖ ^ 2 ≤ B :=
    integral_Icc_le_parseval hg (by norm_num)
  have hn : (Nat.ceil H0 : ℝ) ≤ 2 * H0 := by
    have h1 : (Nat.ceil H0 : ℝ) < H0 + 1 := by
      exact_mod_cast Nat.ceil_lt_add_one (le_of_lt hH0pos)
    linarith
  have hD : ‖(∑' m : ℤ, f0 m * g0 (N - m)) -
      MeasureTheory.integral (MeasureTheory.volume.restrict (M0 ∩ Set.Ico 0 1)) hfun‖ ^ 2 ≤
      2 * H0 * Ups * Real.sqrt A * B := by
    rw [hdiff]
    have hP0 : 0 ≤ ∫ ϑ in S, ‖Sf ϑ‖ ^ 2 :=
      MeasureTheory.integral_nonneg (fun ϑ : ℝ => sq_nonneg (‖Sf ϑ‖))
    have hQ0 : 0 ≤ ∫ ϑ in Set.Icc (0 : ℝ) 1, ‖Sg ϑ‖ ^ 2 :=
      MeasureTheory.integral_nonneg (fun ϑ : ℝ => sq_nonneg (‖Sg ϑ‖))
    have hstep1 : ‖∫ ϑ in S, hfun ϑ‖ ^ 2 ≤
        (Real.sqrt (∫ ϑ in S, ‖Sf ϑ‖ ^ 2) * Real.sqrt (∫ ϑ in Set.Icc 0 1, ‖Sg ϑ‖ ^ 2)) ^ 2 := by
      have h := pow_le_pow_left₀ (norm_nonneg _) (hnorm_le.trans hCS) 2
      exact h
    have hstep2 : (Real.sqrt (∫ ϑ in S, ‖Sf ϑ‖ ^ 2) * Real.sqrt (∫ ϑ in Set.Icc 0 1, ‖Sg ϑ‖ ^ 2)) ^ 2 =
        (∫ ϑ in S, ‖Sf ϑ‖ ^ 2) * (∫ ϑ in Set.Icc (0 : ℝ) 1, ‖Sg ϑ‖ ^ 2) := by
      rw [mul_pow, Real.sq_sqrt hP0, Real.sq_sqrt hQ0]
    rw [hstep2] at hstep1
    have hstep3 : (∫ ϑ in S, ‖Sf ϑ‖ ^ 2) * (∫ ϑ in Set.Icc (0 : ℝ) 1, ‖Sg ϑ‖ ^ 2) ≤
        ((Nat.ceil H0 : ℝ) * s) * B := by
      have h1 : (∫ ϑ in S, ‖Sf ϑ‖ ^ 2) * (∫ ϑ in Set.Icc (0 : ℝ) 1, ‖Sg ϑ‖ ^ 2) ≤
          ((Nat.ceil H0 : ℝ) * s) * (∫ ϑ in Set.Icc (0 : ℝ) 1, ‖Sg ϑ‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hP hQ0
      exact h1.trans (mul_le_mul_of_nonneg_left hQ (by positivity))
    have hstep4 : ((Nat.ceil H0 : ℝ) * s) * B ≤ (2 * H0) * s * B := by
      have h1 : (Nat.ceil H0 : ℝ) * s ≤ 2 * H0 * s := mul_le_mul_of_nonneg_right hn hs_nonneg
      exact mul_le_mul_of_nonneg_right h1 hB_nonneg
    have hstep5 : (2 * H0) * s * B = 2 * H0 * Ups ^ 2 * B := by rw [hUps_sq]
    have hstep6 : 2 * H0 * Ups ^ 2 * B ≤ 2 * H0 * Ups * Real.sqrt A * B := by
      calc 2 * H0 * Ups ^ 2 * B = (2 * H0 * B) * Ups ^ 2 := by ring
        _ ≤ (2 * H0 * B) * (Ups * Real.sqrt A) :=
            mul_le_mul_of_nonneg_left hUps_sq_le (by positivity)
        _ = 2 * H0 * Ups * Real.sqrt A * B := by ring
    calc ‖∫ ϑ in S, hfun ϑ‖ ^ 2
        ≤ (∫ ϑ in S, ‖Sf ϑ‖ ^ 2) * (∫ ϑ in Set.Icc (0 : ℝ) 1, ‖Sg ϑ‖ ^ 2) := hstep1
      _ ≤ ((Nat.ceil H0 : ℝ) * s) * B := hstep3
      _ ≤ (2 * H0) * s * B := hstep4
      _ = 2 * H0 * Ups ^ 2 * B := hstep5
      _ ≤ 2 * H0 * Ups * Real.sqrt A * B := hstep6
  exact hD
