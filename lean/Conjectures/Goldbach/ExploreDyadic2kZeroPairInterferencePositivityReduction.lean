import Mathlib

namespace Conjectures.Goldbach.ExploreDyadic2kZeroPairInterferencePositivityReductionProof

open scoped BigOperators

private lemma integrable_finset_sum' {ι α : Type*} [DecidableEq ι] [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} (s : Finset ι) (f : ι → α → ℂ)
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    MeasureTheory.Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma integral_finset_sum' {ι α : Type*} [DecidableEq ι] [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} (s : Finset ι) (f : ι → α → ℂ)
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    MeasureTheory.integral μ (fun x => ∑ i ∈ s, f i x) =
      ∑ i ∈ s, MeasureTheory.integral μ (f i) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert ha
    have hint_t : MeasureTheory.Integrable (fun x => ∑ i ∈ t, f i x) μ :=
      integrable_finset_sum' t f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [h1, MeasureTheory.integral_add (hf a (Finset.mem_insert_self a t)) hint_t,
      Finset.sum_insert ha, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma integral_Icc_exp_int (m : ℤ) :
    MeasureTheory.integral
        (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1))
        (fun α : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (α : ℂ))) =
      if m = 0 then (1 : ℂ) else 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  split_ifs with hm
  · subst hm
    simp
  · set c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)
    have hc : c ≠ 0 := by
      dsimp only [c]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hmC : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero) hmC
    have hcont : Continuous (fun α : ℝ => Complex.exp (c * (α : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have hderiv : ∀ α ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c) (Complex.exp (c * (α : ℂ))) α := by
      intro α _
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) α := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) (c * 1) α := h1.const_mul c
      have h3 : HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c)
          (Complex.exp (c * (α : ℂ)) * (c * 1) / c) α := h2.cexp.div_const c
      convert h3 using 1
      rw [mul_one, mul_div_cancel_right₀ _ hc]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    have hexp1 : Complex.exp (c * ((1 : ℝ) : ℂ)) = 1 := by
      have harg : c * ((1 : ℝ) : ℂ) = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        dsimp only [c]; push_cast; ring
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I m
    have hexp0 : Complex.exp (c * ((0 : ℝ) : ℂ)) = 1 := by simp
    rw [hexp1, hexp0, sub_self]

private lemma integral_G_sq_exp (N : ℕ) (σ : ℝ) (hN : 2 ≤ N) :
    let G_N : ℝ → ℂ := fun α =>
      ∑ n ∈ Finset.Icc 1 N,
        (((ArithmeticFunction.vonMangoldt n * Real.exp (-(n : ℝ) * σ) : ℝ) : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ)))
    MeasureTheory.integral
        (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1))
        (fun α : ℝ => ((G_N α) ^ 2) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (N : ℂ) * (α : ℂ))) =
      ((Real.exp (-(N : ℝ) * σ) *
        (∑ n ∈ Finset.Icc 1 (N - 1),
          ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (N - n)) : ℝ) : ℂ) := by
  intro G_N
  let c : ℕ → ℂ := fun n =>
    ((ArithmeticFunction.vonMangoldt n * Real.exp (-(n : ℝ) * σ) : ℝ) : ℂ)
  have hexpand : ∀ α : ℝ,
      ((G_N α) ^ 2) * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (N : ℂ) * (α : ℂ)) =
        ∑ n₁ ∈ Finset.Icc 1 N, ∑ n₂ ∈ Finset.Icc 1 N,
          (c n₁ * c n₂) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
              ((((n₁ : ℤ) + (n₂ : ℤ) - (N : ℤ)) : ℤ) : ℂ) * (α : ℂ)) := by
    intro α
    rw [sq]
    dsimp only [G_N, c]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n₂ _ => ?_
    have hexp :
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n₁ : ℂ) * (α : ℂ)) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n₂ : ℂ) * (α : ℂ)) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (N : ℂ) * (α : ℂ)) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          ((((n₁ : ℤ) + (n₂ : ℤ) - (N : ℤ)) : ℤ) : ℂ) * (α : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc
      ((ArithmeticFunction.vonMangoldt n₁ * Real.exp (-(n₁ : ℝ) * σ) : ℝ) : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n₁ : ℂ) * (α : ℂ)) *
          (((ArithmeticFunction.vonMangoldt n₂ * Real.exp (-(n₂ : ℝ) * σ) : ℝ) : ℂ) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n₂ : ℂ) * (α : ℂ))) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (N : ℂ) * (α : ℂ))
        = (((ArithmeticFunction.vonMangoldt n₁ * Real.exp (-(n₁ : ℝ) * σ) : ℝ) : ℂ) *
            ((ArithmeticFunction.vonMangoldt n₂ * Real.exp (-(n₂ : ℝ) * σ) : ℝ) : ℂ)) *
            (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n₁ : ℂ) * (α : ℂ)) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n₂ : ℂ) * (α : ℂ)) *
              Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (N : ℂ) * (α : ℂ))) := by ring
      _ = _ := by rw [hexp]
  simp_rw [hexpand]
  have hint_term : ∀ n₁ n₂ : ℕ,
      MeasureTheory.Integrable
        (fun α : ℝ =>
          (c n₁ * c n₂) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
              ((((n₁ : ℤ) + (n₂ : ℤ) - (N : ℤ)) : ℤ) : ℂ) * (α : ℂ)))
        (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1)) := by
    intro n₁ n₂
    have hcont : Continuous (fun α : ℝ =>
        (c n₁ * c n₂) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            ((((n₁ : ℤ) + (n₂ : ℤ) - (N : ℤ)) : ℤ) : ℂ) * (α : ℂ))) :=
      continuous_const.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    exact hcont.integrableOn_Icc
  rw [integral_finset_sum' (Finset.Icc 1 N) _ (fun n₁ _ =>
    integrable_finset_sum' (Finset.Icc 1 N) _ (fun n₂ _ => hint_term n₁ n₂))]
  have hinner : ∀ n₁ ∈ Finset.Icc 1 N,
      MeasureTheory.integral
          (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1))
          (fun α : ℝ => ∑ n₂ ∈ Finset.Icc 1 N,
            (c n₁ * c n₂) *
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                ((((n₁ : ℤ) + (n₂ : ℤ) - (N : ℤ)) : ℤ) : ℂ) * (α : ℂ))) =
        if n₁ ≤ N - 1 then c n₁ * c (N - n₁) else 0 := by
    intro n₁ hn₁
    have hn₁_ge : 1 ≤ n₁ := (Finset.mem_Icc.mp hn₁).1
    rw [integral_finset_sum' (Finset.Icc 1 N) _ (fun n₂ _ => hint_term n₁ n₂)]
    have hstep : ∀ n₂ : ℕ,
        MeasureTheory.integral
            (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1))
            (fun α : ℝ =>
              (c n₁ * c n₂) *
                Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
                  ((((n₁ : ℤ) + (n₂ : ℤ) - (N : ℤ)) : ℤ) : ℂ) * (α : ℂ))) =
          (c n₁ * c n₂) *
            (if (n₁ : ℤ) + (n₂ : ℤ) - (N : ℤ) = 0 then (1 : ℂ) else 0) := by
      intro n₂
      rw [MeasureTheory.integral_const_mul, integral_Icc_exp_int]
    simp_rw [hstep]
    split_ifs with hle
    · rw [Finset.sum_eq_single (N - n₁)]
      · have hz : (n₁ : ℤ) + ((N - n₁ : ℕ) : ℤ) - (N : ℤ) = 0 := by omega
        simp [hz]
      · intro n₂ _ hne
        have hnz : (n₁ : ℤ) + (n₂ : ℤ) - (N : ℤ) ≠ 0 := by omega
        simp [hnz]
      · intro hnotmem
        exfalso
        exact hnotmem (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    · refine Finset.sum_eq_zero fun n₂ hn₂ => ?_
      have hn₂_ge : 1 ≤ n₂ := (Finset.mem_Icc.mp hn₂).1
      have hnz : (n₁ : ℤ) + (n₂ : ℤ) - (N : ℤ) ≠ 0 := by omega
      simp [hnz]
  rw [Finset.sum_congr rfl hinner]
  rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega : N - 1 ≤ N))]
  · rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hle : n ≤ N - 1 := (Finset.mem_Icc.mp hn).2
    have hleN : n ≤ N := by omega
    simp only [hle, ite_true, c]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    have hexp_eq : Real.exp (-(n : ℝ) * σ) * Real.exp (-((N - n : ℕ) : ℝ) * σ) =
        Real.exp (-(N : ℝ) * σ) := by
      rw [← Real.exp_add]
      congr 1
      rw [Nat.cast_sub hleN]
      ring
    calc
      ArithmeticFunction.vonMangoldt n * Real.exp (-(n : ℝ) * σ) *
          (ArithmeticFunction.vonMangoldt (N - n) * Real.exp (-((N - n : ℕ) : ℝ) * σ))
        = (Real.exp (-(n : ℝ) * σ) * Real.exp (-((N - n : ℕ) : ℝ) * σ)) *
            (ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (N - n)) := by ring
      _ = Real.exp (-(N : ℝ) * σ) *
            (ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (N - n)) := by
          rw [hexp_eq]
  · intro n hn hnot
    have hge : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hgt : ¬ n ≤ N - 1 := by
      intro hle
      exact hnot (Finset.mem_Icc.mpr ⟨hge, hle⟩)
    simp [hgt]

private lemma norm_exp_neg_two_pi_I (N : ℕ) (α : ℝ) :
    ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (N : ℂ) * (α : ℂ))‖ = 1 := by
  have harg : -2 * (Real.pi : ℂ) * Complex.I * (N : ℂ) * (α : ℂ) =
      (((-2 * Real.pi * (N : ℝ) * α : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [harg]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma cauchy_schwarz_nonneg {μ : MeasureTheory.Measure ℝ} (f g : ℝ → ℝ)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf2 : MeasureTheory.Integrable (fun x => f x ^ 2) μ)
    (hg2 : MeasureTheory.Integrable (fun x => g x ^ 2) μ)
    (hfg : MeasureTheory.Integrable (fun x => f x * g x) μ) :
    MeasureTheory.integral μ (fun x => f x * g x) ≤
      Real.sqrt (MeasureTheory.integral μ (fun x => f x ^ 2)) *
        Real.sqrt (MeasureTheory.integral μ (fun x => g x ^ 2)) := by
  set A : ℝ := MeasureTheory.integral μ (fun x => f x ^ 2)
  set B : ℝ := MeasureTheory.integral μ (fun x => f x * g x)
  set C : ℝ := MeasureTheory.integral μ (fun x => g x ^ 2)
  have hA : 0 ≤ A := MeasureTheory.integral_nonneg (fun x => sq_nonneg (f x))
  have hB : 0 ≤ B := MeasureTheory.integral_nonneg (fun x => mul_nonneg (hf_nn x) (hg_nn x))
  have hC : 0 ≤ C := MeasureTheory.integral_nonneg (fun x => sq_nonneg (g x))
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := by
    intro t
    have hpt : ∀ x : ℝ, 0 ≤ t ^ 2 * f x ^ 2 - 2 * t * (f x * g x) + g x ^ 2 := by
      intro x
      nlinarith [sq_nonneg (t * f x - g x)]
    have hint1 : MeasureTheory.Integrable (fun x => t ^ 2 * f x ^ 2) μ := hf2.const_mul (t ^ 2)
    have hint2 : MeasureTheory.Integrable (fun x => 2 * t * (f x * g x)) μ :=
      hfg.const_mul (2 * t)
    have hint12 : MeasureTheory.Integrable (fun x => t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) μ :=
      hint1.sub hint2
    have hge : 0 ≤ MeasureTheory.integral μ
        (fun x => t ^ 2 * f x ^ 2 - 2 * t * (f x * g x) + g x ^ 2) :=
      MeasureTheory.integral_nonneg hpt
    rw [MeasureTheory.integral_add hint12 hg2,
      MeasureTheory.integral_sub hint1 hint2,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hge
    exact hge
  have hsq : B ^ 2 ≤ A * C := by
    rcases eq_or_lt_of_le hA with hA0 | hApos
    · have hB0 : B = 0 := by
        by_contra hBne
        have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hBne)
        have h1 := hquad ((C + 1) / (2 * B))
        rw [← hA0] at h1
        have h2 : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by
          field_simp
        linarith
      rw [hB0, ← hA0]
      norm_num
    · have h1 := hquad (B / A)
      have h2 : (B / A) ^ 2 * A - 2 * (B / A) * B + C = (A * C - B ^ 2) / A := by
        field_simp
        ring
      rw [h2] at h1
      have h3 : 0 ≤ A * C - B ^ 2 := (div_nonneg_iff.mp h1).resolve_right
        (fun h => by linarith [h.2]) |>.1
      linarith
  calc
    B = Real.sqrt (B ^ 2) := (Real.sqrt_sq hB).symm
    _ ≤ Real.sqrt (A * C) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt A * Real.sqrt C := Real.sqrt_mul hA C

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have hexp1 : Real.exp 1 ≤ 4 := by
    have h := Real.exp_one_lt_d9
    linarith
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos (1 / 2 : ℝ)
    nlinarith
  have hlog := Real.log_le_log (Real.exp_pos (1 / 2 : ℝ)) hexp_half
  rwa [Real.log_exp] at hlog

private lemma nat_log_two_le_two_log (N : ℕ) (hN : 1 ≤ N) :
    (Nat.log 2 N : ℝ) ≤ 2 * Real.log (N : ℝ) := by
  have hpow : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hpowR : (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ) := by exact_mod_cast hpow
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 N) hpowR
  rw [Real.log_pow] at hlog
  have hhalf := half_le_log_two
  have hnn : (0 : ℝ) ≤ (Nat.log 2 N : ℝ) := Nat.cast_nonneg _
  have hmul : (Nat.log 2 N : ℝ) * (1 / 2 : ℝ) ≤ (Nat.log 2 N : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hhalf hnn
  linarith

private lemma nat_sqrt_le_real_sqrt (N : ℕ) :
    (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq]
  exact_mod_cast Nat.sqrt_le N

private lemma exists_prime_pair_of_vonMangoldt_gt (N : ℕ) (hN : 4 ≤ N)
    (hgt : 4 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 3 <
      ∑ n ∈ Finset.Icc 1 (N - 1),
        ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (N - n)) :
    ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ + p₂ = N := by
  classical
  by_contra hno
  push Not at hno
  let H : Finset ℕ := (Finset.Icc 1 N).filter (fun m => IsPrimePow m ∧ ¬ Nat.Prime m)
  have hH_card : H.card ≤ Nat.sqrt N * Nat.log 2 N := by
    let B := (Finset.Icc 1 (Nat.sqrt N)) ×ˢ (Finset.Icc 1 (Nat.log 2 N))
    have hsub : H ⊆ B.image (fun pe : ℕ × ℕ => pe.1 ^ pe.2) := by
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmI, hpp, hnotp⟩
      have hmN : m ≤ N := (Finset.mem_Icc.mp hmI).2
      rcases hpp with ⟨p, e, hp_prime, hepos, hpe⟩
      have hp : Nat.Prime p := Nat.prime_iff.mpr hp_prime
      have he2 : 2 ≤ e := by
        by_contra hlt
        have he1 : e = 1 := by omega
        subst he1
        rw [pow_one] at hpe
        subst hpe
        exact hnotp hp
      have hp2 : p * p ≤ N := by
        have h1 : p ^ 2 ≤ p ^ e := Nat.pow_le_pow_right hp.pos he2
        rw [sq] at h1
        omega
      have h2e : 2 ^ e ≤ N := by
        have h1 : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le e
        omega
      have hp_le : p ≤ Nat.sqrt N := Nat.le_sqrt.mpr hp2
      have he_le : e ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) h2e
      refine Finset.mem_image.mpr ⟨(p, e), ?_, hpe⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos, hp_le⟩,
        Finset.mem_Icc.mpr ⟨hepos, he_le⟩⟩
    calc
      H.card ≤ (B.image (fun pe : ℕ × ℕ => pe.1 ^ pe.2)).card := Finset.card_le_card hsub
      _ ≤ B.card := Finset.card_image_le
      _ = (Finset.Icc 1 (Nat.sqrt N)).card * (Finset.Icc 1 (Nat.log 2 N)).card :=
        Finset.card_product _ _
      _ = Nat.sqrt N * Nat.log 2 N := by simp
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hterm : ∀ n ∈ Finset.Icc 1 (N - 1),
      ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (N - n) ≤
        (if n ∈ H then (Real.log (N : ℝ)) ^ 2 else 0) +
        (if N - n ∈ H then (Real.log (N : ℝ)) ^ 2 else 0) := by
    intro n hn
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hnN1⟩
    by_cases hzero : ArithmeticFunction.vonMangoldt n = 0 ∨
        ArithmeticFunction.vonMangoldt (N - n) = 0
    · rcases hzero with h0 | h0
      · rw [h0, zero_mul]
        split_ifs <;> positivity
      · rw [h0, mul_zero]
        split_ifs <;> positivity
    · push Not at hzero
      rcases hzero with ⟨hL1, hL2⟩
      have hpp1 : IsPrimePow n := by
        by_contra hnot
        exact hL1 (ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnot)
      have hpp2 : IsPrimePow (N - n) := by
        by_contra hnot
        exact hL2 (ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnot)
      have hnot_both : ¬ Nat.Prime n ∨ ¬ Nat.Prime (N - n) := by
        by_cases hp1 : Nat.Prime n
        · right
          intro hp2
          exact hno n (N - n) hp1 hp2 (by omega)
        · left
          exact hp1
      have hle1 : ArithmeticFunction.vonMangoldt n ≤ Real.log (N : ℝ) :=
        ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log (by exact_mod_cast (by omega : 0 < n))
            (by exact_mod_cast (by omega : n ≤ N)))
      have hle2 : ArithmeticFunction.vonMangoldt (N - n) ≤ Real.log (N : ℝ) :=
        ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log (by exact_mod_cast (by omega : 0 < N - n))
            (by exact_mod_cast (by omega : N - n ≤ N)))
      have hprod : ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (N - n) ≤
          (Real.log (N : ℝ)) ^ 2 := by
        rw [sq]
        exact mul_le_mul hle1 hle2 ArithmeticFunction.vonMangoldt_nonneg hlogN_nn
      rcases hnot_both with hnp | hnp
      · have hmem : n ∈ H := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hn1, by omega⟩, hpp1, hnp⟩
        simp only [hmem, ite_true]
        have hrhs : (0 : ℝ) ≤ if N - n ∈ H then (Real.log (N : ℝ)) ^ 2 else 0 := by
          split_ifs <;> positivity
        linarith
      · have hmem : N - n ∈ H := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hpp2, hnp⟩
        simp only [hmem, ite_true]
        have hlhs : (0 : ℝ) ≤ if n ∈ H then (Real.log (N : ℝ)) ^ 2 else 0 := by
          split_ifs <;> positivity
        linarith
  have hsum_sym :
      (∑ n ∈ Finset.Icc 1 (N - 1), if N - n ∈ H then (Real.log (N : ℝ)) ^ 2 else 0) =
        ∑ n ∈ Finset.Icc 1 (N - 1), if n ∈ H then (Real.log (N : ℝ)) ^ 2 else 0 := by
    refine Finset.sum_nbij (fun n => N - n) ?_ ?_ ?_ ?_
    · intro n hn
      rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro a ha b hb hab
      dsimp only at hab
      rcases Finset.mem_Icc.mp ha with ⟨_, ha2⟩
      rcases Finset.mem_Icc.mp hb with ⟨_, hb2⟩
      omega
    · intro m hm
      rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩
      exact ⟨N - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
    · intro _ _
      rfl
  have hsum_H :
      (∑ n ∈ Finset.Icc 1 (N - 1), if n ∈ H then (Real.log (N : ℝ)) ^ 2 else 0) ≤
        (H.card : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hsub : (Finset.Icc 1 (N - 1)).filter (fun n => n ∈ H) ⊆ H := by
      intro n hn
      exact (Finset.mem_filter.mp hn).2
    have hcard : (((Finset.Icc 1 (N - 1)).filter (fun n => n ∈ H)).card : ℝ) ≤ (H.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
  have hsum_le :
      (∑ n ∈ Finset.Icc 1 (N - 1),
        ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (N - n)) ≤
        4 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 3 := by
    have h1 :
        (∑ n ∈ Finset.Icc 1 (N - 1),
          ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (N - n)) ≤
          2 * ((H.card : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
      calc
        (∑ n ∈ Finset.Icc 1 (N - 1),
          ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (N - n))
          ≤ ∑ n ∈ Finset.Icc 1 (N - 1),
              ((if n ∈ H then (Real.log (N : ℝ)) ^ 2 else 0) +
               (if N - n ∈ H then (Real.log (N : ℝ)) ^ 2 else 0)) :=
            Finset.sum_le_sum hterm
        _ = (∑ n ∈ Finset.Icc 1 (N - 1), if n ∈ H then (Real.log (N : ℝ)) ^ 2 else 0) +
            (∑ n ∈ Finset.Icc 1 (N - 1), if N - n ∈ H then (Real.log (N : ℝ)) ^ 2 else 0) :=
            Finset.sum_add_distrib
        _ = 2 * ∑ n ∈ Finset.Icc 1 (N - 1), if n ∈ H then (Real.log (N : ℝ)) ^ 2 else 0 := by
            rw [hsum_sym]; ring
        _ ≤ 2 * ((H.card : ℝ) * (Real.log (N : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_H (by norm_num)
    have hH_R : (H.card : ℝ) ≤ 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
      have hcast : (H.card : ℝ) ≤ (Nat.sqrt N : ℝ) * (Nat.log 2 N : ℝ) := by
        exact_mod_cast hH_card
      have hsq := nat_sqrt_le_real_sqrt N
      have hlg := nat_log_two_le_two_log N (by omega)
      calc
        (H.card : ℝ) ≤ (Nat.sqrt N : ℝ) * (Nat.log 2 N : ℝ) := hcast
        _ ≤ Real.sqrt (N : ℝ) * (2 * Real.log (N : ℝ)) :=
          mul_le_mul hsq hlg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
        _ = 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by ring
    calc
      (∑ n ∈ Finset.Icc 1 (N - 1),
        ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (N - n))
        ≤ 2 * ((H.card : ℝ) * (Real.log (N : ℝ)) ^ 2) := h1
      _ ≤ 2 * ((2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) * (Real.log (N : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hH_R (sq_nonneg _)) (by norm_num)
      _ = 4 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 3 := by ring
  linarith

private lemma main_positivity (k : ℕ) (δ C₁ : ℝ) (M R : ℝ → ℂ)
    (hk : 4 ≤ k) (_hδ : 0 < δ) (_hC1 : 0 ≤ C₁) :
    let N : ℕ := 2 ^ k
    let σ : ℝ := 1 / (N : ℝ)
    let μ := MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1)
    let G_N : ℝ → ℂ := fun α =>
      ∑ n ∈ Finset.Icc 1 N,
        (((ArithmeticFunction.vonMangoldt n * Real.exp (-(n : ℝ) * σ) : ℝ) : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ)))
    (∀ α ∈ Set.Icc (0 : ℝ) 1, G_N α = M α + R α) →
    MeasureTheory.AEStronglyMeasurable M μ →
    MeasureTheory.AEStronglyMeasurable R μ →
    MeasureTheory.Integrable (fun α : ℝ => ‖M α‖ ^ 2) μ →
    MeasureTheory.Integrable (fun α : ℝ => ‖R α‖ ^ 2) μ →
    δ * (N : ℝ) ≤
      Real.exp ((N : ℝ) * σ) *
        (MeasureTheory.integral μ (fun α : ℝ =>
          ((M α) ^ 2) *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (N : ℂ) * (α : ℂ)))).re →
    Real.exp ((N : ℝ) * σ) *
      (2 * Real.sqrt (MeasureTheory.integral μ (fun α : ℝ => ‖M α‖ ^ 2)) *
           Real.sqrt (MeasureTheory.integral μ (fun α : ℝ => ‖R α‖ ^ 2)) +
       MeasureTheory.integral μ (fun α : ℝ => ‖R α‖ ^ 2)) ≤
      C₁ * ((N : ℝ) ^ ((3 : ℝ) / 4)) * ((k : ℝ) ^ ((3 : ℝ) / 2)) →
    C₁ * ((N : ℝ) ^ ((3 : ℝ) / 4)) * ((k : ℝ) ^ ((3 : ℝ) / 2)) +
      4 * Real.sqrt (N : ℝ) * ((Real.log (N : ℝ)) ^ 3) < δ * (N : ℝ) →
    ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ + p₂ = N := by
  intro N σ μ G_N hsplit hM_meas hR_meas hM_int hR_int hmain herr hgap
  have hN4 : 4 ≤ N := by
    have h1 : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    dsimp only [N]
    omega
  let e_N : ℝ → ℂ := fun α =>
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (N : ℂ) * (α : ℂ))
  have he_meas : MeasureTheory.AEStronglyMeasurable e_N μ :=
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
  have hM2e_int : MeasureTheory.Integrable (fun α => (M α) ^ 2 * e_N α) μ := by
    refine hM_int.mono' ((hM_meas.pow 2).mul he_meas) (Filter.Eventually.of_forall fun α => ?_)
    rw [norm_mul, norm_pow, norm_exp_neg_two_pi_I, mul_one]
  have hR2e_int : MeasureTheory.Integrable (fun α => (R α) ^ 2 * e_N α) μ := by
    refine hR_int.mono' ((hR_meas.pow 2).mul he_meas) (Filter.Eventually.of_forall fun α => ?_)
    rw [norm_mul, norm_pow, norm_exp_neg_two_pi_I, mul_one]
  have h2MRe_int : MeasureTheory.Integrable (fun α => 2 * M α * R α * e_N α) μ := by
    refine (hM_int.add hR_int).mono'
      ((((hM_meas.const_mul 2).mul hR_meas).mul he_meas))
      (Filter.Eventually.of_forall fun α => ?_)
    have hnorm : ‖2 * M α * R α * e_N α‖ = 2 * ‖M α‖ * ‖R α‖ := by
      rw [norm_mul, norm_mul, norm_mul, norm_exp_neg_two_pi_I, mul_one]
      norm_num
    rw [hnorm]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖M α‖ - ‖R α‖)]
  have hMR_norm_int : MeasureTheory.Integrable (fun α => ‖M α‖ * ‖R α‖) μ := by
    refine (hM_int.add hR_int).mono' (hM_meas.norm.mul hR_meas.norm)
      (Filter.Eventually.of_forall fun α => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖M α‖ - ‖R α‖), norm_nonneg (M α), norm_nonneg (R α)]
  have h_ae : ∀ᵐ α ∂μ,
      ((G_N α) ^ 2) * e_N α =
        ((M α) ^ 2) * e_N α + (2 * M α * R α * e_N α + ((R α) ^ 2) * e_N α) := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with α hα
    rw [hsplit α hα]
    ring
  have herr_int : MeasureTheory.Integrable (fun α => 2 * M α * R α * e_N α + ((R α) ^ 2) * e_N α) μ :=
    h2MRe_int.add hR2e_int
  have hint_split :
      MeasureTheory.integral μ (fun α => ((G_N α) ^ 2) * e_N α) =
        MeasureTheory.integral μ (fun α => ((M α) ^ 2) * e_N α) +
        MeasureTheory.integral μ (fun α => 2 * M α * R α * e_N α + ((R α) ^ 2) * e_N α) := by
    rw [MeasureTheory.integral_congr_ae h_ae, MeasureTheory.integral_add hM2e_int herr_int]
  have herr_norm :
      ‖MeasureTheory.integral μ (fun α => 2 * M α * R α * e_N α + ((R α) ^ 2) * e_N α)‖ ≤
        2 * Real.sqrt (MeasureTheory.integral μ (fun α : ℝ => ‖M α‖ ^ 2)) *
            Real.sqrt (MeasureTheory.integral μ (fun α : ℝ => ‖R α‖ ^ 2)) +
          MeasureTheory.integral μ (fun α : ℝ => ‖R α‖ ^ 2) := by
    have hpt : ∀ α : ℝ,
        ‖2 * M α * R α * e_N α + ((R α) ^ 2) * e_N α‖ ≤
          2 * (‖M α‖ * ‖R α‖) + ‖R α‖ ^ 2 := by
      intro α
      have h1 := norm_add_le (2 * M α * R α * e_N α) (((R α) ^ 2) * e_N α)
      have h2 : ‖2 * M α * R α * e_N α‖ = 2 * (‖M α‖ * ‖R α‖) := by
        rw [norm_mul, norm_mul, norm_mul, norm_exp_neg_two_pi_I, mul_one]
        norm_num
        ring
      have h3 : ‖((R α) ^ 2) * e_N α‖ = ‖R α‖ ^ 2 := by
        rw [norm_mul, norm_pow, norm_exp_neg_two_pi_I, mul_one]
      rw [h2, h3] at h1
      exact h1
    have hcs := cauchy_schwarz_nonneg (fun α => ‖M α‖) (fun α => ‖R α‖)
      (fun α => norm_nonneg _) (fun α => norm_nonneg _) hM_int hR_int hMR_norm_int
    calc
      ‖MeasureTheory.integral μ (fun α => 2 * M α * R α * e_N α + ((R α) ^ 2) * e_N α)‖
        ≤ MeasureTheory.integral μ (fun α => ‖2 * M α * R α * e_N α + ((R α) ^ 2) * e_N α‖) :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ MeasureTheory.integral μ (fun α => 2 * (‖M α‖ * ‖R α‖) + ‖R α‖ ^ 2) :=
          MeasureTheory.integral_mono herr_int.norm
            ((show MeasureTheory.Integrable (fun α => 2 * (‖M α‖ * ‖R α‖)) μ from
                hMR_norm_int.const_mul 2).add hR_int) hpt
      _ = 2 * MeasureTheory.integral μ (fun α => ‖M α‖ * ‖R α‖) +
            MeasureTheory.integral μ (fun α => ‖R α‖ ^ 2) := by
          rw [MeasureTheory.integral_add
              (show MeasureTheory.Integrable (fun α => 2 * (‖M α‖ * ‖R α‖)) μ from
                hMR_norm_int.const_mul 2) hR_int,
            MeasureTheory.integral_const_mul]
      _ ≤ 2 * (Real.sqrt (MeasureTheory.integral μ (fun α : ℝ => ‖M α‖ ^ 2)) *
              Real.sqrt (MeasureTheory.integral μ (fun α : ℝ => ‖R α‖ ^ 2))) +
            MeasureTheory.integral μ (fun α : ℝ => ‖R α‖ ^ 2) := by
          linarith
      _ = _ := by ring
  have hG_re :
      (MeasureTheory.integral μ (fun α => ((G_N α) ^ 2) * e_N α)).re =
        Real.exp (-(N : ℝ) * σ) *
          (∑ n ∈ Finset.Icc 1 (N - 1),
            ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (N - n)) := by
    have h1 := integral_G_sq_exp N σ (by omega)
    dsimp only at h1
    change (MeasureTheory.integral
      (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1))
      (fun α : ℝ => ((G_N α) ^ 2) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (N : ℂ) * (α : ℂ)))).re = _
    rw [h1, Complex.ofReal_re]
  have hsplit_re :
      (MeasureTheory.integral μ (fun α => ((G_N α) ^ 2) * e_N α)).re =
        (MeasureTheory.integral μ (fun α => ((M α) ^ 2) * e_N α)).re +
        (MeasureTheory.integral μ (fun α => 2 * M α * R α * e_N α + ((R α) ^ 2) * e_N α)).re := by
    simpa using congrArg Complex.re hint_split
  have hre_ge :
      (MeasureTheory.integral μ (fun α => ((M α) ^ 2) * e_N α)).re -
        (2 * Real.sqrt (MeasureTheory.integral μ (fun α : ℝ => ‖M α‖ ^ 2)) *
             Real.sqrt (MeasureTheory.integral μ (fun α : ℝ => ‖R α‖ ^ 2)) +
          MeasureTheory.integral μ (fun α : ℝ => ‖R α‖ ^ 2)) ≤
        (MeasureTheory.integral μ (fun α => ((G_N α) ^ 2) * e_N α)).re := by
    have habs : -(MeasureTheory.integral μ
        (fun α => 2 * M α * R α * e_N α + ((R α) ^ 2) * e_N α)).re ≤
        ‖MeasureTheory.integral μ
          (fun α => 2 * M α * R α * e_N α + ((R α) ^ 2) * e_N α)‖ :=
      (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    linarith
  have hexp_pos : 0 < Real.exp ((N : ℝ) * σ) := Real.exp_pos _
  have hmul_ge := mul_le_mul_of_nonneg_left hre_ge hexp_pos.le
  have hcancel :
      Real.exp ((N : ℝ) * σ) *
        (MeasureTheory.integral μ (fun α => ((G_N α) ^ 2) * e_N α)).re =
      ∑ n ∈ Finset.Icc 1 (N - 1),
        ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (N - n) := by
    rw [hG_re, ← mul_assoc, ← Real.exp_add]
    have h0 : (N : ℝ) * σ + -(N : ℝ) * σ = 0 := by ring
    rw [h0, Real.exp_zero, one_mul]
  rw [mul_sub, hcancel] at hmul_ge
  have hR_gt :
      4 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 3 <
        ∑ n ∈ Finset.Icc 1 (N - 1),
          ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (N - n) := by
    linarith
  exact exists_prime_pair_of_vonMangoldt_gt N hN4 hR_gt

end Conjectures.Goldbach.ExploreDyadic2kZeroPairInterferencePositivityReductionProof

open Conjectures.Goldbach.ExploreDyadic2kZeroPairInterferencePositivityReductionProof in
theorem Conjectures.Goldbach.ExploreDyadic2kZeroPairInterferencePositivityReduction : (letI := Classical.propDecidable;
∀ (k : ℕ) (δ C₁ : ℝ) (M R : ℝ → ℂ),
  4 ≤ k → 0 < δ → 0 ≤ C₁ →
  let N : ℕ := 2 ^ k;
  let σ : ℝ := 1 / (N : ℝ);
  let μ := MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1);
  let G_N : ℝ → ℂ := fun α =>
    ∑ n ∈ Finset.Icc 1 N,
      (((ArithmeticFunction.vonMangoldt n * Real.exp (-(n : ℝ) * σ) : ℝ) : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ)));
  (∀ α ∈ Set.Icc (0 : ℝ) 1, G_N α = M α + R α) →
  MeasureTheory.AEStronglyMeasurable M μ →
  MeasureTheory.AEStronglyMeasurable R μ →
  MeasureTheory.Integrable (fun α : ℝ => ‖M α‖ ^ 2) μ →
  MeasureTheory.Integrable (fun α : ℝ => ‖R α‖ ^ 2) μ →
  δ * (N : ℝ) ≤
    Real.exp ((N : ℝ) * σ) *
      (MeasureTheory.integral μ (fun α : ℝ =>
        ((M α) ^ 2) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (N : ℂ) * (α : ℂ)))).re →
  Real.exp ((N : ℝ) * σ) *
    (2 * Real.sqrt (MeasureTheory.integral μ (fun α : ℝ => ‖M α‖ ^ 2)) *
         Real.sqrt (MeasureTheory.integral μ (fun α : ℝ => ‖R α‖ ^ 2)) +
     MeasureTheory.integral μ (fun α : ℝ => ‖R α‖ ^ 2)) ≤
    C₁ * ((N : ℝ) ^ ((3 : ℝ) / 4)) * ((k : ℝ) ^ ((3 : ℝ) / 2)) →
  C₁ * ((N : ℝ) ^ ((3 : ℝ) / 4)) * ((k : ℝ) ^ ((3 : ℝ) / 2)) +
    4 * Real.sqrt (N : ℝ) * ((Real.log (N : ℝ)) ^ 3) < δ * (N : ℝ) →
  ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ + p₂ = N) := by
  intro k δ C₁ M R hk hδ hC1
  exact main_positivity k δ C₁ M R hk hδ hC1
