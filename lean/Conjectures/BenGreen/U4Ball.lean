import Mathlib

namespace BenGreenU4BallAux

noncomputable section

open Finset BigOperators MeasureTheory Set Filter Topology

/-! ### Part 1: Centered residue bound and mod-p injectivity -/

private lemma centered_residue_le_natAbs {p : ℕ} [NeZero p] (v : ℤ) :
    min (v : ZMod p).val (p - (v : ZMod p).val) ≤ v.natAbs := by
  have hp : 0 < p := NeZero.pos p
  by_cases hlt : v.natAbs < p
  · cases v with
    | ofNat a =>
      have ha : a < p := by simpa using hlt
      change min ((a : ℤ) : ZMod p).val (p - ((a : ℤ) : ZMod p).val) ≤ a
      rw [Int.cast_natCast, ZMod.val_natCast_of_lt ha]
      exact Nat.min_le_left _ _
    | negSucc a =>
      have ha : a + 1 < p := by simpa using hlt
      have hval : ((Int.negSucc a : ℤ) : ZMod p).val = p - (a + 1) := by
        have hcast : ((Int.negSucc a : ℤ) : ZMod p) = -(((a + 1 : ℕ) : ZMod p)) := by
          rw [Int.negSucc_eq, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one,
            Nat.cast_succ]
        rw [hcast]
        have hne : ((a + 1 : ℕ) : ZMod p) ≠ 0 := by
          intro h0
          have hval0 : ((a + 1 : ℕ) : ZMod p).val = 0 := by rw [h0, ZMod.val_zero]
          rw [ZMod.val_natCast_of_lt ha] at hval0
          omega
        rw [ZMod.neg_val]
        simp only [hne, ite_false]
        rw [ZMod.val_natCast_of_lt ha]
      rw [hval]
      have hsub : p - (p - (a + 1)) = a + 1 := by omega
      rw [hsub]
      exact Nat.min_le_right _ _
  · have hge : p ≤ v.natAbs := le_of_not_gt hlt
    exact le_trans (le_trans (Nat.min_le_left _ _) (le_of_lt (ZMod.val_lt _))) hge

private lemma centered_residue_sq_le {p : ℕ} [NeZero p] (v : ℤ) :
    ((min (v : ZMod p).val (p - (v : ZMod p).val) : ℕ) : ℝ) ^ 2 ≤ (v : ℝ) ^ 2 := by
  have hle : ((min (v : ZMod p).val (p - (v : ZMod p).val) : ℕ) : ℝ) ≤ (v.natAbs : ℝ) := by
    exact_mod_cast centered_residue_le_natAbs (p := p) v
  have hsq : ((min (v : ZMod p).val (p - (v : ZMod p).val) : ℕ) : ℝ) ^ 2 ≤ (v.natAbs : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hle 2
  have habs : (v.natAbs : ℝ) ^ 2 = (v : ℝ) ^ 2 := by simp
  linarith

private lemma zmod_intCast_inj_of_two_mul_natAbs_lt {p : ℕ} (a b : ℤ)
    (ha : 2 * a.natAbs < p) (hb : 2 * b.natAbs < p)
    (heq : (a : ZMod p) = (b : ZMod p)) : a = b := by
  have hsub : ((a - b : ℤ) : ZMod p) = 0 := by
    rw [Int.cast_sub, heq, sub_self]
  have hdvd : (p : ℤ) ∣ (a - b) := (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) p).mp hsub
  have habs : (a - b).natAbs < p := by
    have h1 : (a - b).natAbs ≤ a.natAbs + b.natAbs := Int.natAbs_sub_le a b
    omega
  obtain ⟨k, hk⟩ := hdvd
  have hk0 : k = 0 := by
    by_contra hne
    have hkn : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hne
    have hmul : (a - b).natAbs = p * k.natAbs := by
      rw [hk, Int.natAbs_mul, Int.natAbs_natCast]
    have hge : p ≤ (a - b).natAbs := by
      rw [hmul]
      exact Nat.le_mul_of_pos_right p hkn
    omega
  rw [hk0, mul_zero] at hk
  exact sub_eq_zero.mp hk

/-! ### Part 2: Continuous Gaussian integrals and tail bounds -/

private lemma integral_gaussian_Ioi_sigma {σ : ℝ} (hσ : 0 < σ) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2 / (2 * σ ^ 2)) = Real.sqrt (2 * Real.pi) * σ / 2 := by
  let b : ℝ := (2 * σ ^ 2)⁻¹
  have hb : 0 < b := by dsimp only [b]; positivity
  have hfun : (fun x : ℝ => Real.exp (-x ^ 2 / (2 * σ ^ 2))) = (fun x : ℝ => Real.exp (-b * x ^ 2)) := by
    ext x
    congr 1
    dsimp only [b]
    ring
  rw [hfun, integral_gaussian_Ioi b]
  congr 1
  have harg : Real.pi / b = (2 * Real.pi) * σ ^ 2 := by
    dsimp only [b]
    field_simp [hσ.ne']
  rw [harg, Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]

private lemma integrableOn_Ioi_gaussian_sigma {σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    IntegrableOn (fun x : ℝ => Real.exp (-x ^ 2 / (2 * σ ^ 2))) (Set.Ioi a) := by
  let b : ℝ := (2 * σ ^ 2)⁻¹
  have hb : 0 < b := by dsimp only [b]; positivity
  have hfun : (fun x : ℝ => Real.exp (-x ^ 2 / (2 * σ ^ 2))) = (fun x : ℝ => Real.exp (-b * x ^ 2)) := by
    ext x; congr 1; dsimp only [b]; ring
  rw [hfun]
  exact (integrable_exp_neg_mul_sq hb).integrableOn

private lemma integral_gaussian_tail_le {σ M : ℝ} (hσ : 0 < σ) (hM : 0 < M) :
    ∫ x in Set.Ioi M, Real.exp (-x ^ 2 / (2 * σ ^ 2)) ≤
      (σ ^ 2 / M) * Real.exp (-M ^ 2 / (2 * σ ^ 2)) := by
  let G : ℝ → ℝ := fun x => -(σ ^ 2 / M) * Real.exp (-x ^ 2 / (2 * σ ^ 2))
  let g' : ℝ → ℝ := fun x => (x / M) * Real.exp (-x ^ 2 / (2 * σ ^ 2))
  have hderiv : ∀ x ∈ Set.Ici M, HasDerivAt G (g' x) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => -t ^ 2 / (2 * σ ^ 2)) (-x / σ ^ 2) x := by
      have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      have hneg := hp.neg.div_const (2 * σ ^ 2)
      convert hneg using 1
      field_simp [hσ.ne']
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t ^ 2 / (2 * σ ^ 2)))
        (Real.exp (-x ^ 2 / (2 * σ ^ 2)) * (-x / σ ^ 2)) x := h1.exp
    have h3 := h2.const_mul (-(σ ^ 2 / M))
    convert h3 using 1
    dsimp only [g']
    field_simp [hσ.ne', hM.ne']
  have hg'pos : ∀ x ∈ Set.Ioi M, 0 ≤ g' x := by
    intro x hx
    have hx0 : 0 < x := lt_trans hM hx
    dsimp only [g']
    positivity
  have htend : Tendsto G atTop (𝓝 0) := by
    have hquad : Tendsto (fun x : ℝ => -x ^ 2 / (2 * σ ^ 2)) atTop atBot := by
      have hsq : Tendsto (fun x : ℝ => x ^ 2) atTop atTop :=
        tendsto_pow_atTop (by norm_num : 2 ≠ 0)
      have hdiv : Tendsto (fun x : ℝ => x ^ 2 / (2 * σ ^ 2)) atTop atTop :=
        hsq.atTop_div_const (by positivity)
      have hcomp : (fun x : ℝ => -x ^ 2 / (2 * σ ^ 2)) =
          (fun y : ℝ => -y) ∘ (fun x : ℝ => x ^ 2 / (2 * σ ^ 2)) := by
        ext x; simp [neg_div]
      rw [hcomp]
      exact tendsto_neg_atTop_atBot.comp hdiv
    have hexp : Tendsto (fun x : ℝ => Real.exp (-x ^ 2 / (2 * σ ^ 2))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hquad
    simpa [G] using hexp.const_mul (-(σ ^ 2 / M))
  have hint_g' : IntegrableOn g' (Set.Ioi M) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hg'pos htend
  have heq : ∫ x in Set.Ioi M, g' x = (σ ^ 2 / M) * Real.exp (-M ^ 2 / (2 * σ ^ 2)) := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hg'pos htend]
    dsimp only [G]
    ring
  rw [← heq]
  refine setIntegral_mono_on (integrableOn_Ioi_gaussian_sigma hσ M) hint_g' measurableSet_Ioi ?_
  intro x hx
  have h1 : 1 ≤ x / M := (one_le_div hM).mpr (le_of_lt hx)
  dsimp only [g']
  nlinarith [Real.exp_pos (-x ^ 2 / (2 * σ ^ 2))]

private lemma integral_gaussian_interval_bounds {σ M : ℝ} (hσ : 0 < σ) (hM : 0 < M) :
    Real.sqrt (2 * Real.pi) * σ / 2 - (σ ^ 2 / M) * Real.exp (-M ^ 2 / (2 * σ ^ 2)) ≤
      ∫ x in (0 : ℝ)..M, Real.exp (-x ^ 2 / (2 * σ ^ 2)) ∧
    ∫ x in (0 : ℝ)..M, Real.exp (-x ^ 2 / (2 * σ ^ 2)) ≤
      Real.sqrt (2 * Real.pi) * σ / 2 := by
  have hint0 : IntegrableOn (fun x : ℝ => Real.exp (-x ^ 2 / (2 * σ ^ 2))) (Set.Ioi (0 : ℝ)) :=
    integrableOn_Ioi_gaussian_sigma hσ 0
  have hintM : IntegrableOn (fun x : ℝ => Real.exp (-x ^ 2 / (2 * σ ^ 2))) (Set.Ioi M) :=
    integrableOn_Ioi_gaussian_sigma hσ M
  have hintIoc : IntegrableOn (fun x : ℝ => Real.exp (-x ^ 2 / (2 * σ ^ 2))) (Set.Ioc 0 M) :=
    hint0.mono_set Set.Ioc_subset_Ioi_self
  have hunion : Set.Ioc (0 : ℝ) M ∪ Set.Ioi M = Set.Ioi (0 : ℝ) := Set.Ioc_union_Ioi_eq_Ioi hM.le
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) M) (Set.Ioi M) := Set.Ioc_disjoint_Ioi_same
  have hsplit : (∫ x in Set.Ioc (0 : ℝ) M, Real.exp (-x ^ 2 / (2 * σ ^ 2))) +
      (∫ x in Set.Ioi M, Real.exp (-x ^ 2 / (2 * σ ^ 2))) =
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x ^ 2 / (2 * σ ^ 2)) := by
    rw [← setIntegral_union hdisj measurableSet_Ioi hintIoc hintM, hunion]
  rw [intervalIntegral.integral_of_le hM.le]
  rw [integral_gaussian_Ioi_sigma hσ] at hsplit
  have htail_nonneg : 0 ≤ ∫ x in Set.Ioi M, Real.exp (-x ^ 2 / (2 * σ ^ 2)) :=
    setIntegral_nonneg measurableSet_Ioi fun x _ => (Real.exp_pos _).le
  have htail_le := integral_gaussian_tail_le hσ hM
  constructor <;> linarith

private lemma integral_sq_gaussian_eq {σ M : ℝ} (hσ : 0 < σ) (_hM : 0 ≤ M) :
    ∫ x in (0 : ℝ)..M, x ^ 2 * Real.exp (-x ^ 2 / (2 * σ ^ 2)) =
      σ ^ 2 * (∫ x in (0 : ℝ)..M, Real.exp (-x ^ 2 / (2 * σ ^ 2))) -
      σ ^ 2 * M * Real.exp (-M ^ 2 / (2 * σ ^ 2)) := by
  let F : ℝ → ℝ := fun x => -σ ^ 2 * x * Real.exp (-x ^ 2 / (2 * σ ^ 2))
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) M,
      HasDerivAt F ((x ^ 2 - σ ^ 2) * Real.exp (-x ^ 2 / (2 * σ ^ 2))) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => -σ ^ 2 * t) (-σ ^ 2) x := by
      simpa using (hasDerivAt_id x).const_mul (-σ ^ 2)
    have h2 : HasDerivAt (fun t : ℝ => -t ^ 2 / (2 * σ ^ 2)) (-x / σ ^ 2) x := by
      have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
      convert hp.neg.div_const (2 * σ ^ 2) using 1
      field_simp [hσ.ne']
    have hprod := h1.mul h2.exp
    convert hprod using 1
    field_simp [hσ.ne']
    ring
  have hcont : Continuous (fun x : ℝ => (x ^ 2 - σ ^ 2) * Real.exp (-x ^ 2 / (2 * σ ^ 2))) := by
    fun_prop
  have hftc : ∫ x in (0 : ℝ)..M, (x ^ 2 - σ ^ 2) * Real.exp (-x ^ 2 / (2 * σ ^ 2)) =
      F M - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 M)
  have hF0 : F 0 = 0 := by simp [F]
  have hcont1 : Continuous (fun x : ℝ => x ^ 2 * Real.exp (-x ^ 2 / (2 * σ ^ 2))) := by fun_prop
  have hcont2 : Continuous (fun x : ℝ => σ ^ 2 * Real.exp (-x ^ 2 / (2 * σ ^ 2))) := by fun_prop
  have hsub :
      ∫ x in (0 : ℝ)..M, (x ^ 2 - σ ^ 2) * Real.exp (-x ^ 2 / (2 * σ ^ 2)) =
        (∫ x in (0 : ℝ)..M, x ^ 2 * Real.exp (-x ^ 2 / (2 * σ ^ 2))) -
        σ ^ 2 * (∫ x in (0 : ℝ)..M, Real.exp (-x ^ 2 / (2 * σ ^ 2))) := by
    have hfn : (fun x : ℝ => (x ^ 2 - σ ^ 2) * Real.exp (-x ^ 2 / (2 * σ ^ 2))) =
        (fun x : ℝ => x ^ 2 * Real.exp (-x ^ 2 / (2 * σ ^ 2)) -
          σ ^ 2 * Real.exp (-x ^ 2 / (2 * σ ^ 2))) := by ext x; ring
    rw [hfn, intervalIntegral.integral_sub (hcont1.intervalIntegrable 0 M)
      (hcont2.intervalIntegrable 0 M), intervalIntegral.integral_const_mul]
  rw [hsub, hF0, sub_zero] at hftc
  dsimp only [F] at hftc
  linarith

/-! ### Part 3: 1D truncated discrete Gaussian partition function and 2nd moment -/

private def discGaussZ (σ : ℝ) (M : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), Real.exp (-((k : ℝ) ^ 2) / (2 * σ ^ 2))

private def discGaussS2 (σ : ℝ) (M : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ((k : ℝ) ^ 2) * Real.exp (-((k : ℝ) ^ 2) / (2 * σ ^ 2))

private lemma sum_Icc_even (M : ℕ) (f : ℝ → ℝ) (heven : ∀ x, f (-x) = f x) :
    ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f (k : ℝ) =
      f 0 + 2 * ∑ k ∈ Finset.range M, f ((k + 1 : ℕ) : ℝ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hsplit : Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) =
        insert (-((M + 1 : ℕ) : ℤ)) (insert ((M + 1 : ℕ) : ℤ) (Finset.Icc (-(M : ℤ)) (M : ℤ))) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot1 : -((M + 1 : ℕ) : ℤ) ∉ insert ((M + 1 : ℕ) : ℤ) (Finset.Icc (-(M : ℤ)) (M : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnot2 : ((M + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert hnot1, Finset.sum_insert hnot2, ih, Finset.sum_range_succ]
    have hneg : f (((-((M + 1 : ℕ) : ℤ) : ℤ) : ℝ)) = f (((M + 1 : ℕ) : ℝ)) := by
      push_cast
      exact heven _
    rw [hneg]
    push_cast
    ring

private lemma intervalIntegral_sum_nat (f : ℝ → ℝ) (hcont : Continuous f) (M : ℕ) :
    ∫ x in (0 : ℝ)..(M : ℝ), f x = ∑ k ∈ Finset.range M, ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), f x := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ← ih]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (M : ℝ)) (hcont.intervalIntegrable (M : ℝ) ((M + 1 : ℕ) : ℝ))).symm

private lemma discGaussZ_vs_integral {σ : ℝ} (hσ : 0 < σ) (M : ℕ) :
    2 * (∫ x in (0 : ℝ)..(M : ℝ), Real.exp (-x ^ 2 / (2 * σ ^ 2))) - 1 ≤ discGaussZ σ M ∧
    discGaussZ σ M ≤ 2 * (∫ x in (0 : ℝ)..(M : ℝ), Real.exp (-x ^ 2 / (2 * σ ^ 2))) + 1 := by
  let f : ℝ → ℝ := fun x => Real.exp (-x ^ 2 / (2 * σ ^ 2))
  have hcont : Continuous f := by dsimp only [f]; fun_prop
  have heven : ∀ x, f (-x) = f x := fun x => by dsimp only [f]; simp
  have hanti : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → f y ≤ f x := by
    intro x y hx hxy
    dsimp only [f]
    apply Real.exp_le_exp.mpr
    have hsq : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx hxy 2
    have hdiv : x ^ 2 / (2 * σ ^ 2) ≤ y ^ 2 / (2 * σ ^ 2) :=
      div_le_div_of_nonneg_right hsq (by positivity)
    rw [neg_div, neg_div]
    linarith
  have hZ : discGaussZ σ M = 1 + 2 * ∑ k ∈ Finset.range M, f ((k + 1 : ℕ) : ℝ) := by
    unfold discGaussZ
    have h := sum_Icc_even M f heven
    simpa [f] using h
  have hint_eq := intervalIntegral_sum_nat f hcont M
  have hstep_le : ∀ k : ℕ, ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), f x ≤ f (k : ℝ) := by
    intro k
    have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    calc ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), f x
        ≤ ∫ _x in (k : ℝ)..((k + 1 : ℕ) : ℝ), f (k : ℝ) := by
          refine intervalIntegral.integral_mono_on hle
            (hcont.intervalIntegrable (k : ℝ) ((k + 1 : ℕ) : ℝ))
            intervalIntegrable_const fun x hx => hanti (Nat.cast_nonneg k) hx.1
      _ = f (k : ℝ) := by simp
  have hstep_ge : ∀ k : ℕ, f ((k + 1 : ℕ) : ℝ) ≤ ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), f x := by
    intro k
    have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    calc f ((k + 1 : ℕ) : ℝ)
        = ∫ _x in (k : ℝ)..((k + 1 : ℕ) : ℝ), f ((k + 1 : ℕ) : ℝ) := by simp
      _ ≤ ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), f x := by
          refine intervalIntegral.integral_mono_on hle intervalIntegrable_const
            (hcont.intervalIntegrable (k : ℝ) ((k + 1 : ℕ) : ℝ))
            fun x hx => hanti (le_trans (Nat.cast_nonneg k) hx.1) hx.2
  have hsum_upper : ∑ k ∈ Finset.range M, f ((k + 1 : ℕ) : ℝ) ≤
      ∫ x in (0 : ℝ)..(M : ℝ), f x := by
    rw [hint_eq]
    exact Finset.sum_le_sum fun k _ => hstep_ge k
  have hsum_lower : ∫ x in (0 : ℝ)..(M : ℝ), f x ≤
      1 + ∑ k ∈ Finset.range M, f ((k + 1 : ℕ) : ℝ) := by
    rw [hint_eq]
    have h1 : ∑ k ∈ Finset.range M, ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), f x ≤
        ∑ k ∈ Finset.range M, f (k : ℝ) := Finset.sum_le_sum fun k _ => hstep_le k
    have h2 : ∑ k ∈ Finset.range M, f (k : ℝ) ≤ 1 + ∑ k ∈ Finset.range M, f ((k + 1 : ℕ) : ℝ) := by
      cases M with
      | zero => simp
      | succ m =>
        rw [Finset.sum_range_succ', Finset.sum_range_succ]
        have hf0 : f (0 : ℕ) = 1 := by simp [f]
        have hfm : 0 ≤ f ((m + 1 : ℕ) : ℝ) := (Real.exp_pos _).le
        linarith
    linarith
  rw [hZ]
  constructor <;> linarith

private lemma deriv_sq_gaussian_bound {σ x : ℝ} (hσ : 0 < σ) (hx : 0 ≤ x) :
    |(2 * x - x ^ 3 / σ ^ 2) * Real.exp (-x ^ 2 / (2 * σ ^ 2))| ≤ 4 * σ := by
  set u := x / σ with hu_def
  have hu0 : 0 ≤ u := div_nonneg hx hσ.le
  have hexp_ge : 1 + u ^ 2 / 2 + u ^ 4 / 8 ≤ Real.exp (u ^ 2 / 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ u ^ 2 / 2) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    linarith
  have h2u : 2 * u ≤ 2 * Real.exp (u ^ 2 / 2) := by
    have : 0 ≤ (u - 1) ^ 2 + 1 + u ^ 4 / 4 := by positivity
    nlinarith
  have hu3 : u ^ 3 ≤ 2 * Real.exp (u ^ 2 / 2) := by
    have : 0 ≤ u ^ 2 * (u - 2) ^ 2 + 8 := by positivity
    nlinarith
  have hsum_u : 2 * u + u ^ 3 ≤ 4 * Real.exp (u ^ 2 / 2) := by linarith
  have hexp_pos : 0 < Real.exp (u ^ 2 / 2) := Real.exp_pos _
  have hinv : Real.exp (-x ^ 2 / (2 * σ ^ 2)) = (Real.exp (u ^ 2 / 2))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    dsimp only [u]
    field_simp [hσ.ne']
  have hrewrite : (2 * x - x ^ 3 / σ ^ 2) = σ * (2 * u - u ^ 3) := by
    dsimp only [u]
    field_simp [hσ.ne']
  rw [hrewrite, hinv, abs_mul, abs_mul, abs_of_pos hσ, abs_of_pos (inv_pos.mpr hexp_pos)]
  have habs_u : |2 * u - u ^ 3| ≤ 2 * u + u ^ 3 := by
    calc |2 * u - u ^ 3| ≤ |2 * u| + |u ^ 3| := abs_sub _ _
      _ = 2 * u + u ^ 3 := by rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  have hdiv_le : |2 * u - u ^ 3| * (Real.exp (u ^ 2 / 2))⁻¹ ≤ 4 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hexp_pos]
    linarith
  nlinarith

private lemma discGaussS2_vs_integral {σ : ℝ} (hσ : 0 < σ) (M : ℕ) :
    |discGaussS2 σ M - 2 * ∫ x in (0 : ℝ)..(M : ℝ), x ^ 2 * Real.exp (-x ^ 2 / (2 * σ ^ 2))| ≤
      8 * σ * (M : ℝ) + 4 * σ ^ 2 := by
  let g : ℝ → ℝ := fun x => x ^ 2 * Real.exp (-x ^ 2 / (2 * σ ^ 2))
  let g' : ℝ → ℝ := fun x => (2 * x - x ^ 3 / σ ^ 2) * Real.exp (-x ^ 2 / (2 * σ ^ 2))
  have hcont : Continuous g := by dsimp only [g]; fun_prop
  have heven : ∀ x, g (-x) = g x := fun x => by dsimp only [g]; simp
  have hderiv : ∀ x : ℝ, HasDerivAt g (g' x) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have h2 : HasDerivAt (fun t : ℝ => -t ^ 2 / (2 * σ ^ 2)) (-x / σ ^ 2) x := by
      convert h1.neg.div_const (2 * σ ^ 2) using 1
      field_simp [hσ.ne']
    have hprod := h1.mul h2.exp
    convert hprod using 1
    dsimp only [g']
    field_simp [hσ.ne']
    ring
  have hstep : ∀ k : ℕ, |g (k : ℝ) - ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), g x| ≤ 4 * σ := by
    intro k
    have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    have hconst : g (k : ℝ) = ∫ _x in (k : ℝ)..((k + 1 : ℕ) : ℝ), g (k : ℝ) := by simp
    rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const
      (hcont.intervalIntegrable (k : ℝ) ((k + 1 : ℕ) : ℝ))]
    have hpt : ∀ x ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ), |g (k : ℝ) - g x| ≤ 4 * σ := by
      intro x hx
      have hlip : ∀ y ∈ Set.Icc (k : ℝ) x, ‖g' y‖ ≤ 4 * σ := by
        intro y hy
        rw [Real.norm_eq_abs]
        exact deriv_sq_gaussian_bound hσ (le_trans (Nat.cast_nonneg k) hy.1)
      have hmvt : ‖g x - g (k : ℝ)‖ ≤ (4 * σ) * ‖x - (k : ℝ)‖ :=
        Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := g) (f' := g') (s := Set.Icc (k : ℝ) x) (C := 4 * σ)
          (fun y _ => (hderiv y).hasDerivWithinAt) hlip (convex_Icc _ _)
          ⟨le_refl _, hx.1⟩ ⟨hx.1, le_refl _⟩
      rw [abs_sub_comm, ← Real.norm_eq_abs]
      have hdx : ‖x - (k : ℝ)‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx.1)]
        have : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        linarith [hx.2]
      nlinarith
    have habs_int :
        |∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (g (k : ℝ) - g x)| ≤
          ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), |g (k : ℝ) - g x| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm hle (f := fun x => g (k : ℝ) - g x)
    have hbound : ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), |g (k : ℝ) - g x| ≤
        ∫ _x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (4 * σ) := by
      refine intervalIntegral.integral_mono_on hle
        ((continuous_const.sub hcont).abs.intervalIntegrable (k : ℝ) ((k + 1 : ℕ) : ℝ))
        intervalIntegrable_const hpt
    have hval : ∫ _x in (k : ℝ)..((k + 1 : ℕ) : ℝ), (4 * σ) = 4 * σ := by simp
    linarith
  have hsum_diff :
      |(∑ k ∈ Finset.range M, g (k : ℝ)) - ∫ x in (0 : ℝ)..(M : ℝ), g x| ≤ 4 * σ * (M : ℝ) := by
    rw [intervalIntegral_sum_nat g hcont M, ← Finset.sum_sub_distrib]
    calc |∑ k ∈ Finset.range M, (g (k : ℝ) - ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), g x)|
        ≤ ∑ k ∈ Finset.range M, |g (k : ℝ) - ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), g x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range M, (4 * σ) := Finset.sum_le_sum fun k _ => hstep k
      _ = 4 * σ * (M : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hS2_eq : discGaussS2 σ M = 2 * (∑ k ∈ Finset.range M, g (k : ℝ)) + 2 * g (M : ℝ) := by
    unfold discGaussS2
    have h := sum_Icc_even M g heven
    have hg0 : g 0 = 0 := by simp [g]
    have hshift : ∑ k ∈ Finset.range M, g ((k + 1 : ℕ) : ℝ) =
        (∑ k ∈ Finset.range M, g (k : ℝ)) + g (M : ℝ) := by
      cases M with
      | zero => simp [g]
      | succ m =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ']
        simp [g]
    rw [h, hg0, zero_add, hshift]
    ring
  have hgM_nonneg : 0 ≤ g (M : ℝ) := by dsimp only [g]; positivity
  have hgM_le : g (M : ℝ) ≤ 2 * σ ^ 2 := by
    dsimp only [g]
    have hexp : 1 + (M : ℝ) ^ 2 / (2 * σ ^ 2) ≤ Real.exp ((M : ℝ) ^ 2 / (2 * σ ^ 2)) := by
      linarith [Real.add_one_le_exp ((M : ℝ) ^ 2 / (2 * σ ^ 2))]
    have hpos : 0 < Real.exp ((M : ℝ) ^ 2 / (2 * σ ^ 2)) := Real.exp_pos _
    have hinv : Real.exp (-(M : ℝ) ^ 2 / (2 * σ ^ 2)) =
        (Real.exp ((M : ℝ) ^ 2 / (2 * σ ^ 2)))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hinv, ← div_eq_mul_inv, div_le_iff₀ hpos]
    have h1 : (M : ℝ) ^ 2 / (2 * σ ^ 2) ≤ Real.exp ((M : ℝ) ^ 2 / (2 * σ ^ 2)) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * σ ^ 2)
    have h3 : 2 * σ ^ 2 * ((M : ℝ) ^ 2 / (2 * σ ^ 2)) = (M : ℝ) ^ 2 := by field_simp [hσ.ne']
    linarith
  rw [hS2_eq]
  have hrewrite :
      2 * ∑ k ∈ Finset.range M, g (k : ℝ) + 2 * g (M : ℝ) -
        2 * ∫ x in (0 : ℝ)..(M : ℝ), g x =
      2 * ((∑ k ∈ Finset.range M, g (k : ℝ)) - ∫ x in (0 : ℝ)..(M : ℝ), g x) + 2 * g (M : ℝ) := by
    ring
  rw [hrewrite]
  calc |2 * ((∑ k ∈ Finset.range M, g (k : ℝ)) - ∫ x in (0 : ℝ)..(M : ℝ), g x) + 2 * g (M : ℝ)|
      ≤ |2 * ((∑ k ∈ Finset.range M, g (k : ℝ)) - ∫ x in (0 : ℝ)..(M : ℝ), g x)| + |2 * g (M : ℝ)| :=
        abs_add_le _ _
    _ = 2 * |(∑ k ∈ Finset.range M, g (k : ℝ)) - ∫ x in (0 : ℝ)..(M : ℝ), g x| + 2 * g (M : ℝ) := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_nonneg (mul_nonneg (by norm_num) hgM_nonneg)]
    _ ≤ 2 * (4 * σ * (M : ℝ)) + 2 * (2 * σ ^ 2) := by linarith
    _ = 8 * σ * (M : ℝ) + 4 * σ ^ 2 := by ring

private lemma gaussian_exp_decay_bound {L σ : ℝ} {M : ℕ} (hL2 : 2 ≤ L) (hσ : 0 < σ)
    (hM_ge : L * σ ≤ (M : ℝ)) :
    Real.exp (-(M : ℝ) ^ 2 / (2 * σ ^ 2)) ≤ 16 / L ^ 4 := by
  have hL_pos : 0 < L := by linarith
  have h1 : Real.exp (-(M : ℝ) ^ 2 / (2 * σ ^ 2)) ≤ Real.exp (-L ^ 2 / 2) := by
    apply Real.exp_le_exp.mpr
    have hsq : L ^ 2 * σ ^ 2 ≤ (M : ℝ) ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hM_ge 2
    have hdiv : L ^ 2 * σ ^ 2 / (2 * σ ^ 2) ≤ (M : ℝ) ^ 2 / (2 * σ ^ 2) :=
      div_le_div_of_nonneg_right hsq (by positivity)
    have heq : L ^ 2 * σ ^ 2 / (2 * σ ^ 2) = L ^ 2 / 2 := by field_simp [hσ.ne']
    rw [neg_div, neg_div]
    linarith
  have h2 : Real.exp (-L ^ 2 / 2) ≤ 16 / L ^ 4 := by
    have hexp_half : L ^ 2 / 4 ≤ Real.exp (L ^ 2 / 4) := by
      linarith [Real.add_one_le_exp (L ^ 2 / 4)]
    have hsq_exp : L ^ 4 / 16 ≤ Real.exp (L ^ 2 / 2) := by
      have hmul : (L ^ 2 / 4) ^ 2 ≤ (Real.exp (L ^ 2 / 4)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hexp_half 2
      have heq1 : (L ^ 2 / 4) ^ 2 = L ^ 4 / 16 := by ring
      have heq2 : (Real.exp (L ^ 2 / 4)) ^ 2 = Real.exp (L ^ 2 / 2) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      linarith
    have hpos : 0 < Real.exp (L ^ 2 / 2) := Real.exp_pos _
    rw [show -L ^ 2 / 2 = -(L ^ 2 / 2) by ring, Real.exp_neg, ← one_div,
      div_le_div_iff₀ hpos (by positivity)]
    linarith
  linarith

private lemma discGaussZ_approx {γ σ : ℝ} (hγ0 : 0 < γ) (_hγ4 : γ < 1 / 4) :
    let L : ℝ := max 2 (384 / γ)
    let M : ℕ := Nat.ceil (L * σ)
    max 1 (80 * L / γ) ≤ σ →
    (1 - γ / 4) * Real.sqrt (2 * Real.pi) * σ ≤ discGaussZ σ M ∧
    discGaussZ σ M ≤ (1 + γ / 4) * Real.sqrt (2 * Real.pi) * σ := by
  intro L M hσ_ge
  have hL2 : 2 ≤ L := le_max_left _ _
  have hL_γ : 384 / γ ≤ L := le_max_right _ _
  have hL_pos : 0 < L := by linarith
  have hσ1 : 1 ≤ σ := le_trans (le_max_left _ _) hσ_ge
  have hσ_Lγ : 80 * L / γ ≤ σ := le_trans (le_max_right _ _) hσ_ge
  have hσ_pos : 0 < σ := by linarith
  have hM_ge : L * σ ≤ (M : ℝ) := Nat.le_ceil (L * σ)
  have hM_pos : 0 < (M : ℝ) := by nlinarith
  have hsqrt2pi : 2 ≤ Real.sqrt (2 * Real.pi) := by
    conv_lhs => rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    apply Real.sqrt_le_sqrt
    linarith [Real.pi_gt_three]
  have hexp_decay := gaussian_exp_decay_bound hL2 hσ_pos hM_ge
  obtain ⟨hI_lb, hI_ub⟩ := integral_gaussian_interval_bounds hσ_pos hM_pos
  obtain ⟨hZ_lb, hZ_ub⟩ := discGaussZ_vs_integral hσ_pos M
  have h96L : 96 / L ≤ γ / 4 := by
    rw [div_le_iff₀ hL_pos]
    have h1 := mul_le_mul_of_nonneg_left hL_γ hγ0.le
    have h2 : γ * (384 / γ) = 384 := by field_simp [hγ0.ne']
    linarith
  have h20L : 20 * L ≤ γ / 4 * σ := by
    have h1 := mul_le_mul_of_nonneg_left hσ_Lγ hγ0.le
    have h2 : γ * (80 * L / γ) = 80 * L := by field_simp [hγ0.ne']
    linarith
  have htail_Z : 2 * (σ ^ 2 / (M : ℝ)) * Real.exp (-(M : ℝ) ^ 2 / (2 * σ ^ 2)) ≤ γ / 4 * σ := by
    have h1 : σ ^ 2 / (M : ℝ) ≤ σ / L := by
      rw [div_le_div_iff₀ hM_pos hL_pos]
      nlinarith
    have h2 : 2 * (σ ^ 2 / (M : ℝ)) * Real.exp (-(M : ℝ) ^ 2 / (2 * σ ^ 2)) ≤
        2 * (σ / L) * (16 / L ^ 4) := by
      have hexp_nn : 0 ≤ Real.exp (-(M : ℝ) ^ 2 / (2 * σ ^ 2)) := (Real.exp_pos _).le
      calc 2 * (σ ^ 2 / (M : ℝ)) * Real.exp (-(M : ℝ) ^ 2 / (2 * σ ^ 2))
          ≤ 2 * (σ / L) * Real.exp (-(M : ℝ) ^ 2 / (2 * σ ^ 2)) := by nlinarith
        _ ≤ 2 * (σ / L) * (16 / L ^ 4) :=
            mul_le_mul_of_nonneg_left hexp_decay (by positivity)
    have h3 : 2 * (σ / L) * (16 / L ^ 4) ≤ (96 / L) * σ := by
      have hL4 : (1 : ℝ) ≤ L ^ 4 := one_le_pow₀ (by linarith : (1 : ℝ) ≤ L)
      have h32 : 32 / L ^ 4 ≤ 96 := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < L ^ 4)]
        linarith
      have hre1 : 2 * (σ / L) * (16 / L ^ 4) = (32 / L ^ 4) * (σ / L) := by ring
      have hre2 : 96 * (σ / L) = (96 / L) * σ := by ring
      have hmul := mul_le_mul_of_nonneg_right h32 (by positivity : 0 ≤ σ / L)
      linarith
    have h4 : (96 / L) * σ ≤ γ / 4 * σ := mul_le_mul_of_nonneg_right h96L hσ_pos.le
    linarith
  have h1_le_γσ : 1 ≤ γ / 4 * σ := by linarith
  have hhalf_le : γ / 2 * σ ≤ γ / 4 * Real.sqrt (2 * Real.pi) * σ := by nlinarith
  have h1_le_sqrt : 1 ≤ γ / 4 * Real.sqrt (2 * Real.pi) * σ := by nlinarith
  constructor <;> linarith

private lemma discGaussS2_approx {γ σ : ℝ} (hγ0 : 0 < γ) (_hγ4 : γ < 1 / 4) :
    let L : ℝ := max 2 (384 / γ)
    let M : ℕ := Nat.ceil (L * σ)
    max 1 (80 * L / γ) ≤ σ →
    (1 - γ / 4) * Real.sqrt (2 * Real.pi) * σ ^ 3 ≤ discGaussS2 σ M ∧
    discGaussS2 σ M ≤ (1 + γ / 4) * Real.sqrt (2 * Real.pi) * σ ^ 3 := by
  intro L M hσ_ge
  have hL2 : 2 ≤ L := le_max_left _ _
  have hL_γ : 384 / γ ≤ L := le_max_right _ _
  have hL_pos : 0 < L := by linarith
  have hσ1 : 1 ≤ σ := le_trans (le_max_left _ _) hσ_ge
  have hσ_Lγ : 80 * L / γ ≤ σ := le_trans (le_max_right _ _) hσ_ge
  have hσ_pos : 0 < σ := by linarith
  have hM_ge : L * σ ≤ (M : ℝ) := Nat.le_ceil (L * σ)
  have hM_le : (M : ℝ) ≤ 2 * L * σ := by
    have hlt : (M : ℝ) < L * σ + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : 1 ≤ L * σ := by nlinarith
    linarith
  have hM_pos : 0 < (M : ℝ) := by nlinarith
  have hsqrt2pi : 2 ≤ Real.sqrt (2 * Real.pi) := by
    conv_lhs => rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    apply Real.sqrt_le_sqrt
    linarith [Real.pi_gt_three]
  have hexp_decay := gaussian_exp_decay_bound hL2 hσ_pos hM_ge
  obtain ⟨hI_lb, hI_ub⟩ := integral_gaussian_interval_bounds hσ_pos hM_pos
  have hS2_int := integral_sq_gaussian_eq hσ_pos hM_pos.le
  have hS2_disc := abs_le.mp (discGaussS2_vs_integral hσ_pos M)
  have h96L : 96 / L ≤ γ / 4 := by
    rw [div_le_iff₀ hL_pos]
    have h1 := mul_le_mul_of_nonneg_left hL_γ hγ0.le
    have h2 : γ * (384 / γ) = 384 := by field_simp [hγ0.ne']
    linarith
  have h20L : 20 * L ≤ γ / 4 * σ := by
    have h1 := mul_le_mul_of_nonneg_left hσ_Lγ hγ0.le
    have h2 : γ * (80 * L / γ) = 80 * L := by field_simp [hγ0.ne']
    linarith
  have htail_S2 :
      2 * σ ^ 2 * (σ ^ 2 / (M : ℝ) + (M : ℝ)) * Real.exp (-(M : ℝ) ^ 2 / (2 * σ ^ 2)) ≤
        γ / 4 * σ ^ 3 := by
    have h1 : σ ^ 2 / (M : ℝ) ≤ σ := by
      rw [div_le_iff₀ hM_pos]
      nlinarith
    have hsum : σ ^ 2 / (M : ℝ) + (M : ℝ) ≤ 3 * L * σ := by nlinarith
    have hexp_nn : 0 ≤ Real.exp (-(M : ℝ) ^ 2 / (2 * σ ^ 2)) := (Real.exp_pos _).le
    have hpart1 : 2 * σ ^ 2 * (σ ^ 2 / (M : ℝ) + (M : ℝ)) ≤ 2 * σ ^ 2 * (3 * L * σ) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    have h2 : 2 * σ ^ 2 * (σ ^ 2 / (M : ℝ) + (M : ℝ)) * Real.exp (-(M : ℝ) ^ 2 / (2 * σ ^ 2)) ≤
        2 * σ ^ 2 * (3 * L * σ) * (16 / L ^ 4) :=
      le_trans (mul_le_mul_of_nonneg_right hpart1 hexp_nn)
        (mul_le_mul_of_nonneg_left hexp_decay (by positivity))
    have h3 : 2 * σ ^ 2 * (3 * L * σ) * (16 / L ^ 4) ≤ (96 / L) * σ ^ 3 := by
      have hre : 2 * σ ^ 2 * (3 * L * σ) * (16 / L ^ 4) = (96 / L) * σ ^ 3 * (1 / L ^ 2) := by
        field_simp [hL_pos.ne']; ring
      rw [hre]
      have h1L2 : 1 / L ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
      have := mul_le_mul_of_nonneg_left h1L2 (by positivity : 0 ≤ (96 / L) * σ ^ 3)
      linarith
    have h4 : (96 / L) * σ ^ 3 ≤ γ / 4 * σ ^ 3 :=
      mul_le_mul_of_nonneg_right h96L (by positivity)
    linarith
  have hdisc_S2 : 8 * σ * (M : ℝ) + 4 * σ ^ 2 ≤ γ / 4 * σ ^ 3 := by
    have h1 : 8 * σ * (M : ℝ) ≤ 16 * L * σ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hM_le (by positivity : 0 ≤ 8 * σ)
      linarith
    have h2 : 4 * σ ^ 2 ≤ 4 * L * σ ^ 2 := by nlinarith
    have h3 : 20 * L * σ ^ 2 ≤ γ / 4 * σ ^ 3 := by
      have := mul_le_mul_of_nonneg_right h20L (sq_nonneg σ)
      linarith
    linarith
  have hhalf_le : γ / 2 * σ ^ 3 ≤ γ / 4 * Real.sqrt (2 * Real.pi) * σ ^ 3 := by
    have := mul_le_mul_of_nonneg_right hsqrt2pi (by positivity : 0 ≤ γ / 4 * σ ^ 3)
    linarith
  have hqtr_le : γ / 4 * σ ^ 3 ≤ γ / 4 * Real.sqrt (2 * Real.pi) * σ ^ 3 := by
    have : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by linarith
    have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ γ / 4 * σ ^ 3)
    linarith
  constructor
  · have h1 : Real.sqrt (2 * Real.pi) * σ ^ 3 -
        2 * σ ^ 2 * (σ ^ 2 / (M : ℝ) + (M : ℝ)) * Real.exp (-(M : ℝ) ^ 2 / (2 * σ ^ 2)) ≤
        2 * ∫ x in (0 : ℝ)..(M : ℝ), x ^ 2 * Real.exp (-x ^ 2 / (2 * σ ^ 2)) := by
      rw [hS2_int]
      have hmul := mul_le_mul_of_nonneg_left hI_lb (by positivity : 0 ≤ 2 * σ ^ 2)
      linarith
    linarith [hS2_disc.1]
  · have h1 : 2 * ∫ x in (0 : ℝ)..(M : ℝ), x ^ 2 * Real.exp (-x ^ 2 / (2 * σ ^ 2)) ≤
        Real.sqrt (2 * Real.pi) * σ ^ 3 := by
      rw [hS2_int]
      have hmul := mul_le_mul_of_nonneg_left hI_ub (by positivity : 0 ≤ 2 * σ ^ 2)
      have hneg : 0 ≤ σ ^ 2 * (M : ℝ) * Real.exp (-(M : ℝ) ^ 2 / (2 * σ ^ 2)) := by positivity
      linarith
    linarith [hS2_disc.2]

private lemma discGauss_moments {γ σ : ℝ} (hγ0 : 0 < γ) (hγ4 : γ < 1 / 4) :
    let L : ℝ := max 2 (384 / γ)
    let M : ℕ := Nat.ceil (L * σ)
    max 1 (80 * L / γ) ≤ σ →
    0 < discGaussZ σ M ∧
    (1 - γ / 4) * Real.sqrt (2 * Real.pi) * σ ≤ discGaussZ σ M ∧
    discGaussS2 σ M / discGaussZ σ M ≤ (1 + γ) * σ ^ 2 ∧
    (1 - γ) * σ ^ 2 ≤ discGaussS2 σ M / discGaussZ σ M := by
  intro L M hσ_ge
  have hσ_pos : 0 < σ := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hσ_ge)
  obtain ⟨hZ_lower, hZ_upper⟩ := discGaussZ_approx hγ0 hγ4 hσ_ge
  obtain ⟨hS2_lower, hS2_upper⟩ := discGaussS2_approx hγ0 hγ4 hσ_ge
  have h1γ : 0 < 1 - γ / 4 := by linarith
  have hZ_pos : 0 < discGaussZ σ M := by
    have : 0 < (1 - γ / 4) * Real.sqrt (2 * Real.pi) * σ := by positivity
    linarith
  refine ⟨hZ_pos, hZ_lower, ?_, ?_⟩
  · rw [div_le_iff₀ hZ_pos]
    have hcoef : 1 + γ / 4 ≤ (1 + γ) * (1 - γ / 4) := by nlinarith
    have h1 : (1 + γ / 4) * (Real.sqrt (2 * Real.pi) * σ ^ 3) ≤
        ((1 + γ) * (1 - γ / 4)) * (Real.sqrt (2 * Real.pi) * σ ^ 3) :=
      mul_le_mul_of_nonneg_right hcoef (by positivity)
    have h2 : (1 + γ) * σ ^ 2 * ((1 - γ / 4) * Real.sqrt (2 * Real.pi) * σ) ≤
        (1 + γ) * σ ^ 2 * discGaussZ σ M :=
      mul_le_mul_of_nonneg_left hZ_lower (by positivity)
    linarith
  · rw [le_div_iff₀ hZ_pos]
    have h1γ' : 0 ≤ 1 - γ := by linarith
    have hcoef : (1 - γ) * (1 + γ / 4) ≤ 1 - γ / 4 := by nlinarith
    have h1 : (1 - γ) * σ ^ 2 * discGaussZ σ M ≤
        (1 - γ) * σ ^ 2 * ((1 + γ / 4) * Real.sqrt (2 * Real.pi) * σ) :=
      mul_le_mul_of_nonneg_left hZ_upper (by positivity)
    have h2 : ((1 - γ) * (1 + γ / 4)) * (Real.sqrt (2 * Real.pi) * σ ^ 3) ≤
        (1 - γ / 4) * (Real.sqrt (2 * Real.pi) * σ ^ 3) :=
      mul_le_mul_of_nonneg_right hcoef (by positivity)
    linarith

/-! ### Part 4: Finite product Chebyshev inequality -/

private lemma sum_prod_weight_one_factor {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (w : Ω → ℝ) (hw_sum : ∑ ω : Ω, w ω = 1) {m : ℕ} (i : Fin m) (f : Ω → ℝ) :
    ∑ x : Fin m → Ω, (∏ k : Fin m, w (x k)) * f (x i) = ∑ ω : Ω, w ω * f ω := by
  let g : Fin m → Ω → ℝ := fun k ω => if k = i then w ω * f ω else w ω
  have hpoint : ∀ x : Fin m → Ω, (∏ k : Fin m, w (x k)) * f (x i) = ∏ k : Fin m, g k (x k) := by
    intro x
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hgi : g i (x i) = w (x i) * f (x i) := by simp [g]
    have hrest : ∏ k ∈ Finset.univ.erase i, g k (x k) = ∏ k ∈ Finset.univ.erase i, w (x k) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      simp [g, (mem_erase.mp hk).1]
    rw [hgi, hrest]
    ring
  simp_rw [hpoint]
  rw [← Fintype.prod_sum g]
  rw [Finset.prod_eq_single i]
  · simp [g]
  · intro k _ hki
    simp [g, hki, hw_sum]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma sum_prod_weight_two_factors {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (w : Ω → ℝ) (hw_sum : ∑ ω : Ω, w ω = 1) {m : ℕ} {i j : Fin m} (hij : i ≠ j)
    (f : Ω → ℝ) :
    ∑ x : Fin m → Ω, (∏ k : Fin m, w (x k)) * (f (x i) * f (x j)) =
      (∑ ω : Ω, w ω * f ω) ^ 2 := by
  let g : Fin m → Ω → ℝ := fun k ω => if k = i ∨ k = j then w ω * f ω else w ω
  have hpoint : ∀ x : Fin m → Ω,
      (∏ k : Fin m, w (x k)) * (f (x i) * f (x j)) = ∏ k : Fin m, g k (x k) := by
    intro x
    have hj_in : j ∈ Finset.univ.erase i := mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ hj_in]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ hj_in]
    have hgi : g i (x i) = w (x i) * f (x i) := by simp [g]
    have hgj : g j (x j) = w (x j) * f (x j) := by simp [g]
    have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, g k (x k) =
        ∏ k ∈ (Finset.univ.erase i).erase j, w (x k) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hkj : k ≠ j := (mem_erase.mp hk).1
      have hki : k ≠ i := (mem_erase.mp (mem_erase.mp hk).2).1
      simp [g, hki, hkj]
    rw [hgi, hgj, hrest]
    ring
  simp_rw [hpoint]
  rw [← Fintype.prod_sum g]
  have hj_in : j ∈ Finset.univ.erase i := mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ hj_in]
  have hgi : ∑ ω : Ω, g i ω = ∑ ω : Ω, w ω * f ω := by simp [g]
  have hgj : ∑ ω : Ω, g j ω = ∑ ω : Ω, w ω * f ω := by simp [g]
  have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, ∑ ω : Ω, g k ω = 1 := by
    refine Finset.prod_eq_one fun k hk => ?_
    have hkj : k ≠ j := (mem_erase.mp hk).1
    have hki : k ≠ i := (mem_erase.mp (mem_erase.mp hk).2).1
    simp [g, hki, hkj, hw_sum]
  rw [hgi, hgj, hrest, mul_one, sq]

private lemma finite_product_chebyshev {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (w : Ω → ℝ) (hw_nn : ∀ ω, 0 ≤ w ω) (hw_sum : ∑ ω : Ω, w ω = 1)
    (X : Ω → ℝ) {B : ℝ} (hB : ∀ ω, |X ω| ≤ B) (m : ℕ) {t : ℝ} (ht : 0 < t) :
    let μ : ℝ := ∑ ω : Ω, w ω * X ω
    let W : (Fin m → Ω) → ℝ := fun x => ∏ i : Fin m, w (x i)
    ∑ x ∈ Finset.univ.filter (fun x : Fin m → Ω => t < |∑ i : Fin m, X (x i) - (m : ℝ) * μ|), W x ≤
      4 * (m : ℝ) * B ^ 2 / t ^ 2 := by
  classical
  intro μ W
  let Y : Ω → ℝ := fun ω => X ω - μ
  have hY_mean : ∑ ω : Ω, w ω * Y ω = 0 := by
    dsimp only [Y, μ]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul]
    ring
  have hμ_abs : |μ| ≤ B := by
    calc |μ| ≤ ∑ ω : Ω, |w ω * X ω| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ ω : Ω, w ω * |X ω| := by
          refine Finset.sum_congr rfl fun ω _ => by rw [abs_mul, abs_of_nonneg (hw_nn ω)]
      _ ≤ ∑ ω : Ω, w ω * B :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hB ω) (hw_nn ω)
      _ = B := by rw [← Finset.sum_mul, hw_sum, one_mul]
  have hY_sq : ∀ ω : Ω, (Y ω) ^ 2 ≤ 4 * B ^ 2 := by
    intro ω
    have h1 : |Y ω| ≤ 2 * B := by
      dsimp only [Y]
      calc |X ω - μ| ≤ |X ω| + |μ| := abs_sub _ _
        _ ≤ B + B := add_le_add (hB ω) hμ_abs
        _ = 2 * B := by ring
    have h2 : |Y ω| ^ 2 ≤ (2 * B) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at h2
    linarith
  have hY_var : ∑ ω : Ω, w ω * (Y ω) ^ 2 ≤ 4 * B ^ 2 := by
    calc ∑ ω : Ω, w ω * (Y ω) ^ 2
        ≤ ∑ ω : Ω, w ω * (4 * B ^ 2) :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hY_sq ω) (hw_nn ω)
      _ = 4 * B ^ 2 := by rw [← Finset.sum_mul, hw_sum, one_mul]
  have hsecond : ∑ x : Fin m → Ω, W x * (∑ i : Fin m, Y (x i)) ^ 2 ≤ 4 * (m : ℝ) * B ^ 2 := by
    have hexp : ∀ x : Fin m → Ω,
        W x * (∑ i : Fin m, Y (x i)) ^ 2 =
          ∑ i : Fin m, ∑ j : Fin m, W x * (Y (x i) * Y (x j)) := by
      intro x
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    have hinner : ∀ i : Fin m,
        ∑ j : Fin m, ∑ x : Fin m → Ω, W x * (Y (x i) * Y (x j)) =
          ∑ ω : Ω, w ω * (Y ω) ^ 2 := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp_rw [← sq]
        exact sum_prod_weight_one_factor w hw_sum i (fun ω => (Y ω) ^ 2)
      · intro j _ hji
        rw [sum_prod_weight_two_factors w hw_sum hji.symm Y, hY_mean, zero_pow (by norm_num)]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    calc ∑ x : Fin m → Ω, W x * (∑ i : Fin m, Y (x i)) ^ 2
        = ∑ x : Fin m → Ω, ∑ i : Fin m, ∑ j : Fin m, W x * (Y (x i) * Y (x j)) :=
          Finset.sum_congr rfl fun x _ => hexp x
      _ = ∑ i : Fin m, ∑ x : Fin m → Ω, ∑ j : Fin m, W x * (Y (x i) * Y (x j)) := Finset.sum_comm
      _ = ∑ i : Fin m, ∑ j : Fin m, ∑ x : Fin m → Ω, W x * (Y (x i) * Y (x j)) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ _i : Fin m, ∑ ω : Ω, w ω * (Y ω) ^ 2 := Finset.sum_congr rfl fun i _ => hinner i
      _ = (m : ℝ) * ∑ ω : Ω, w ω * (Y ω) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (m : ℝ) * (4 * B ^ 2) := mul_le_mul_of_nonneg_left hY_var (Nat.cast_nonneg m)
      _ = 4 * (m : ℝ) * B ^ 2 := by ring
  have hW_nn : ∀ x : Fin m → Ω, 0 ≤ W x := fun x => Finset.prod_nonneg fun i _ => hw_nn (x i)
  let Bad := Finset.univ.filter (fun x : Fin m → Ω => t < |∑ i : Fin m, X (x i) - (m : ℝ) * μ|)
  have hmarkov : (∑ x ∈ Bad, W x) * t ^ 2 ≤ ∑ x : Fin m → Ω, W x * (∑ i : Fin m, Y (x i)) ^ 2 := by
    rw [Finset.sum_mul]
    calc ∑ x ∈ Bad, W x * t ^ 2
        ≤ ∑ x ∈ Bad, W x * (∑ i : Fin m, Y (x i)) ^ 2 := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hlt : t < |∑ i : Fin m, X (x i) - (m : ℝ) * μ| := (mem_filter.mp hx).2
          have heq : ∑ i : Fin m, Y (x i) = ∑ i : Fin m, X (x i) - (m : ℝ) * μ := by
            dsimp only [Y]
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
          rw [heq]
          have hsq : t ^ 2 ≤ (∑ i : Fin m, X (x i) - (m : ℝ) * μ) ^ 2 := by
            conv_rhs => rw [← sq_abs]
            exact pow_le_pow_left₀ ht.le hlt.le 2
          exact mul_le_mul_of_nonneg_left hsq (hW_nn x)
      _ ≤ ∑ x : Fin m → Ω, W x * (∑ i : Fin m, Y (x i)) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_univ Bad)
            (fun x _ _ => mul_nonneg (hW_nn x) (sq_nonneg _))
  rw [le_div_iff₀ (sq_pos_of_pos ht)]
  linarith

/-! ### Part 5: Single-coordinate (y, h) expectations -/

private lemma symm_sum_odd_zero (M : ℕ) (f : ℝ → ℝ) (heven : ∀ x, f (-x) = f x) :
    ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f (k : ℝ) * (k : ℝ) = 0 := by
  have hneg :
      ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f (k : ℝ) * (k : ℝ) =
        ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f ((-k : ℤ) : ℝ) * ((-k : ℤ) : ℝ) := by
    refine Finset.sum_bij (fun k _ => -k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    · intro k₁ _ k₂ _ h; exact neg_injective h
    · intro k hk
      refine ⟨-k, ?_, neg_neg k⟩
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    · intro k _; rw [neg_neg]
  have hneg2 :
      ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f ((-k : ℤ) : ℝ) * ((-k : ℤ) : ℝ) =
        -(∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f (k : ℝ) * (k : ℝ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Int.cast_neg, heven (k : ℝ)]
    ring
  linarith

private abbrev CoordSpace (d M_c M_h : ℕ) :=
  {y : ℤ // y ∈ Finset.Icc (-(M_c : ℤ)) (M_c : ℤ)} ×
  (Fin d → {h : ℤ // h ∈ Finset.Icc (-(M_h : ℤ)) (M_h : ℤ)})

private def coordWeight {d M_c M_h : ℕ} (σ_c σ_h : ℝ) (ω : CoordSpace d M_c M_h) : ℝ :=
  (Real.exp (-((ω.1.1 : ℝ) ^ 2) / (2 * σ_c ^ 2)) / discGaussZ σ_c M_c) *
    ∏ j : Fin d, (Real.exp (-(((ω.2 j).1 : ℝ) ^ 2) / (2 * σ_h ^ 2)) / discGaussZ σ_h M_h)

private def coordVS {d M_c M_h : ℕ} (S : Finset (Fin d)) (ω : CoordSpace d M_c M_h) : ℝ :=
  ((ω.1.1 - (∑ j : Fin d, (ω.2 j).1) / 2 + ∑ j ∈ S, (ω.2 j).1 : ℤ) : ℝ)

private def coordAFun {d M_c M_h : ℕ} (σ_c σ_h : ℝ) (ω : CoordSpace d M_c M_h) : ℝ :=
  ((ω.1.1 : ℝ) ^ 2) / (2 * σ_c ^ 2) + ∑ j : Fin d, (((ω.2 j).1 : ℝ) ^ 2) / (2 * σ_h ^ 2)

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) (s t : Finset α) :
    ∑ a ∈ s ∪ t, f a ≤ (∑ a ∈ s, f a) + ∑ a ∈ t, f a := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hinter : 0 ≤ ∑ a ∈ s ∩ t, f a := Finset.sum_nonneg fun a _ => hf a
  linarith

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] {f : β → ℝ}
    (hf : ∀ b, 0 ≤ f b) (s : Finset α) (t : α → Finset β) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact le_trans (sum_union_le_of_nonneg hf (t a) (s.biUnion t)) (add_le_add (le_refl _) ih)

private lemma single_coord_expectations {d M_c M_h : ℕ} {σ_c σ_h : ℝ}
    (_hσc : 0 < σ_c) (_hσh : 0 < σ_h) :
    let E_c := discGaussS2 σ_c M_c / discGaussZ σ_c M_c
    let E_h := discGaussS2 σ_h M_h / discGaussZ σ_h M_h
    (∀ ω : CoordSpace d M_c M_h, 0 ≤ coordWeight σ_c σ_h ω) ∧
    (∑ ω : CoordSpace d M_c M_h, coordWeight σ_c σ_h ω = 1) ∧
    (∀ S : Finset (Fin d), ∑ ω : CoordSpace d M_c M_h, coordWeight σ_c σ_h ω * (coordVS S ω) ^ 2 ≤
      E_c + (d : ℝ) / 4 * E_h + (d : ℝ) / 2 * Real.sqrt E_h + 1 / 4) ∧
    (∑ ω : CoordSpace d M_c M_h, coordWeight σ_c σ_h ω * coordAFun σ_c σ_h ω =
      E_c / (2 * σ_c ^ 2) + (d : ℝ) * E_h / (2 * σ_h ^ 2)) := by
  classical
  intro E_c E_h
  let Ic := Finset.Icc (-(M_c : ℤ)) (M_c : ℤ)
  let Ih := Finset.Icc (-(M_h : ℤ)) (M_h : ℤ)
  let Ω := CoordSpace d M_c M_h
  let Pc : {y : ℤ // y ∈ Ic} → ℝ :=
    fun y => Real.exp (-((y.1 : ℝ) ^ 2) / (2 * σ_c ^ 2)) / discGaussZ σ_c M_c
  let Ph : {h : ℤ // h ∈ Ih} → ℝ :=
    fun h => Real.exp (-((h.1 : ℝ) ^ 2) / (2 * σ_h ^ 2)) / discGaussZ σ_h M_h
  let w : Ω → ℝ := coordWeight σ_c σ_h
  let vS : Finset (Fin d) → Ω → ℝ := coordVS
  let aFun : Ω → ℝ := coordAFun σ_c σ_h
  have hZc_pos : 0 < discGaussZ σ_c M_c := by
    unfold discGaussZ
    exact Finset.sum_pos (fun _ _ => Real.exp_pos _)
      ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hZh_pos : 0 < discGaussZ σ_h M_h := by
    unfold discGaussZ
    exact Finset.sum_pos (fun _ _ => Real.exp_pos _)
      ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hPc_nn : ∀ y, 0 ≤ Pc y := fun y => by dsimp only [Pc]; positivity
  have hPh_nn : ∀ h, 0 ≤ Ph h := fun h => by dsimp only [Ph]; positivity
  have hPc_sum : ∑ y : {y : ℤ // y ∈ Ic}, Pc y = 1 := by
    dsimp only [Pc]
    rw [← Finset.sum_div, Finset.univ_eq_attach, Finset.sum_attach Ic
      (fun k => Real.exp (-((k : ℝ) ^ 2) / (2 * σ_c ^ 2)))]
    exact div_self hZc_pos.ne'
  have hPh_sum : ∑ h : {h : ℤ // h ∈ Ih}, Ph h = 1 := by
    dsimp only [Ph]
    rw [← Finset.sum_div, Finset.univ_eq_attach, Finset.sum_attach Ih
      (fun k => Real.exp (-((k : ℝ) ^ 2) / (2 * σ_h ^ 2)))]
    exact div_self hZh_pos.ne'
  have hPh_prod_sum : ∑ h : Fin d → {h : ℤ // h ∈ Ih}, ∏ j : Fin d, Ph (h j) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin d) (u : {h : ℤ // h ∈ Ih}) => Ph u)]
    simp only [hPh_sum, Finset.prod_const_one]
  have hPc_mean : ∑ y : {y : ℤ // y ∈ Ic}, Pc y * (y.1 : ℝ) = 0 := by
    have h1 : ∑ y : {y : ℤ // y ∈ Ic}, Pc y * (y.1 : ℝ) =
        (∑ k ∈ Ic, Real.exp (-((k : ℝ) ^ 2) / (2 * σ_c ^ 2)) * (k : ℝ)) / discGaussZ σ_c M_c := by
      rw [Finset.sum_div, Finset.univ_eq_attach]
      trans ∑ y ∈ Ic.attach,
          Real.exp (-((y.1 : ℝ) ^ 2) / (2 * σ_c ^ 2)) * (y.1 : ℝ) / discGaussZ σ_c M_c
      · refine Finset.sum_congr rfl fun y _ => by dsimp only [Pc]; ring
      · exact Finset.sum_attach Ic
          (fun k => Real.exp (-((k : ℝ) ^ 2) / (2 * σ_c ^ 2)) * (k : ℝ) / discGaussZ σ_c M_c)
    rw [h1, symm_sum_odd_zero M_c (fun x => Real.exp (-x ^ 2 / (2 * σ_c ^ 2))) (fun x => by simp),
      zero_div]
  have hPh_mean : ∑ h : {h : ℤ // h ∈ Ih}, Ph h * (h.1 : ℝ) = 0 := by
    have h1 : ∑ h : {h : ℤ // h ∈ Ih}, Ph h * (h.1 : ℝ) =
        (∑ k ∈ Ih, Real.exp (-((k : ℝ) ^ 2) / (2 * σ_h ^ 2)) * (k : ℝ)) / discGaussZ σ_h M_h := by
      rw [Finset.sum_div, Finset.univ_eq_attach]
      trans ∑ h ∈ Ih.attach,
          Real.exp (-((h.1 : ℝ) ^ 2) / (2 * σ_h ^ 2)) * (h.1 : ℝ) / discGaussZ σ_h M_h
      · refine Finset.sum_congr rfl fun h _ => by dsimp only [Ph]; ring
      · exact Finset.sum_attach Ih
          (fun k => Real.exp (-((k : ℝ) ^ 2) / (2 * σ_h ^ 2)) * (k : ℝ) / discGaussZ σ_h M_h)
    rw [h1, symm_sum_odd_zero M_h (fun x => Real.exp (-x ^ 2 / (2 * σ_h ^ 2))) (fun x => by simp),
      zero_div]
  have hPc_sq : ∑ y : {y : ℤ // y ∈ Ic}, Pc y * (y.1 : ℝ) ^ 2 = E_c := by
    dsimp only [E_c, discGaussS2]
    rw [Finset.sum_div, Finset.univ_eq_attach]
    trans ∑ y ∈ Ic.attach,
        ((y.1 : ℝ) ^ 2) * Real.exp (-((y.1 : ℝ) ^ 2) / (2 * σ_c ^ 2)) / discGaussZ σ_c M_c
    · refine Finset.sum_congr rfl fun y _ => by dsimp only [Pc]; ring
    · exact Finset.sum_attach Ic
        (fun k => ((k : ℝ) ^ 2) * Real.exp (-((k : ℝ) ^ 2) / (2 * σ_c ^ 2)) / discGaussZ σ_c M_c)
  have hPh_sq : ∑ h : {h : ℤ // h ∈ Ih}, Ph h * (h.1 : ℝ) ^ 2 = E_h := by
    dsimp only [E_h, discGaussS2]
    rw [Finset.sum_div, Finset.univ_eq_attach]
    trans ∑ h ∈ Ih.attach,
        ((h.1 : ℝ) ^ 2) * Real.exp (-((h.1 : ℝ) ^ 2) / (2 * σ_h ^ 2)) / discGaussZ σ_h M_h
    · refine Finset.sum_congr rfl fun h _ => by dsimp only [Ph]; ring
    · exact Finset.sum_attach Ih
        (fun k => ((k : ℝ) ^ 2) * Real.exp (-((k : ℝ) ^ 2) / (2 * σ_h ^ 2)) / discGaussZ σ_h M_h)
  have hPh_abs : ∑ h : {h : ℤ // h ∈ Ih}, Ph h * |(h.1 : ℝ)| ≤ Real.sqrt E_h := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset {h : ℤ // h ∈ Ih})
      (fun h => Real.sqrt (Ph h)) (fun h => Real.sqrt (Ph h) * |(h.1 : ℝ)|)
    have hlhs : ∑ h : {h : ℤ // h ∈ Ih},
        Real.sqrt (Ph h) * (Real.sqrt (Ph h) * |(h.1 : ℝ)|) =
        ∑ h : {h : ℤ // h ∈ Ih}, Ph h * |(h.1 : ℝ)| := by
      refine Finset.sum_congr rfl fun h _ => by
        rw [← mul_assoc, Real.mul_self_sqrt (hPh_nn h)]
    have hrhs1 : ∑ h : {h : ℤ // h ∈ Ih}, (Real.sqrt (Ph h)) ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt (hPh_nn _)]
      exact hPh_sum
    have hrhs2 : ∑ h : {h : ℤ // h ∈ Ih}, (Real.sqrt (Ph h) * |(h.1 : ℝ)|) ^ 2 = E_h := by
      rw [← hPh_sq]
      refine Finset.sum_congr rfl fun h _ => by
        rw [mul_pow, Real.sq_sqrt (hPh_nn h), sq_abs]
    rw [hlhs, hrhs1, hrhs2, one_mul] at hcs
    have hnn : 0 ≤ ∑ h : {h : ℤ // h ∈ Ih}, Ph h * |(h.1 : ℝ)| :=
      Finset.sum_nonneg fun h _ => mul_nonneg (hPh_nn h) (abs_nonneg _)
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hcs
  have hw_nn : ∀ ω : Ω, 0 ≤ w ω := fun ω =>
    mul_nonneg (hPc_nn ω.1) (Finset.prod_nonneg fun j _ => hPh_nn (ω.2 j))
  have hw_sum : ∑ ω : Ω, w ω = 1 := by
    dsimp only [Ω, w, coordWeight]
    rw [Fintype.sum_prod_type]
    have h1 : ∀ y : {y : ℤ // y ∈ Ic},
        ∑ h : Fin d → {h : ℤ // h ∈ Ih},
          Pc y * ∏ j : Fin d, Ph (h j) = Pc y := fun y => by
      rw [← Finset.mul_sum, hPh_prod_sum, mul_one]
    have h2 : ∑ y : {y : ℤ // y ∈ Ic}, ∑ h : Fin d → {h : ℤ // h ∈ Ih},
        (Real.exp (-((y.1 : ℝ) ^ 2) / (2 * σ_c ^ 2)) / discGaussZ σ_c M_c) *
          ∏ j : Fin d, (Real.exp (-(((h j).1 : ℝ) ^ 2) / (2 * σ_h ^ 2)) / discGaussZ σ_h M_h) =
        ∑ y : {y : ℤ // y ∈ Ic}, Pc y :=
      Finset.sum_congr rfl fun y _ => h1 y
    rw [h2]
    exact hPc_sum
  refine ⟨hw_nn, hw_sum, ?_, ?_⟩
  · -- Ball expectation for each subset S
    intro S
    let eps : Fin d → ℝ := fun j => if j ∈ S then 1 else -1
    let rem : (Fin d → {h : ℤ // h ∈ Ih}) → ℝ := fun h =>
      ((((∑ j : Fin d, (h j).1) % 2 : ℤ) : ℝ) / 2)
    let lin : (Fin d → {h : ℤ // h ∈ Ih}) → ℝ := fun h =>
      (1 / 2) * ∑ j : Fin d, eps j * ((h j).1 : ℝ)
    have hvS_eq : ∀ ω : Ω, vS S ω = (ω.1.1 : ℝ) + (rem ω.2 + lin ω.2) := by
      intro ω
      dsimp only [vS, coordVS, rem, lin, eps]
      have hdiv_mod : (∑ j : Fin d, (ω.2 j).1) =
          2 * ((∑ j : Fin d, (ω.2 j).1) / 2) + (∑ j : Fin d, (ω.2 j).1) % 2 :=
        (Int.mul_ediv_add_emod _ 2).symm
      have hdiv_mod_r : ((∑ j : Fin d, (ω.2 j).1 : ℤ) : ℝ) =
          2 * (((∑ j : Fin d, (ω.2 j).1) / 2 : ℤ) : ℝ) +
          (((∑ j : Fin d, (ω.2 j).1) % 2 : ℤ) : ℝ) := by exact_mod_cast hdiv_mod
      have hsplit_sum :
          ∑ j : Fin d, (if j ∈ S then (1 : ℝ) else -1) * ((ω.2 j).1 : ℝ) =
            2 * (∑ j ∈ S, ((ω.2 j).1 : ℝ)) - ∑ j : Fin d, ((ω.2 j).1 : ℝ) := by
        have h1 : ∀ j : Fin d,
            (if j ∈ S then (1 : ℝ) else -1) * ((ω.2 j).1 : ℝ) =
              2 * (if j ∈ S then ((ω.2 j).1 : ℝ) else 0) - ((ω.2 j).1 : ℝ) := by
          intro j; split_ifs <;> ring
        simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_mem,
          Finset.univ_inter]
      push_cast at hdiv_mod_r ⊢
      linarith
    have hrem_bounds : ∀ h, 0 ≤ rem h ∧ rem h ≤ 1 / 2 := by
      intro h
      dsimp only [rem]
      have h0 : (0 : ℤ) ≤ (∑ j : Fin d, (h j).1) % 2 := Int.emod_nonneg _ (by norm_num)
      have h2 : (∑ j : Fin d, (h j).1) % 2 < 2 := Int.emod_lt_of_pos _ (by norm_num)
      have h1 : (∑ j : Fin d, (h j).1) % 2 ≤ 1 := by omega
      have h0r : (0 : ℝ) ≤ (((∑ j : Fin d, (h j).1) % 2 : ℤ) : ℝ) := by exact_mod_cast h0
      have h1r : (((∑ j : Fin d, (h j).1) % 2 : ℤ) : ℝ) ≤ 1 := by exact_mod_cast h1
      constructor <;> linarith
    have hexpand : ∑ ω : Ω, w ω * (vS S ω) ^ 2 =
        E_c + ∑ h : Fin d → {h : ℤ // h ∈ Ih},
          (∏ j : Fin d, Ph (h j)) * (rem h + lin h) ^ 2 := by
      have hw_def : ∀ (y : {y : ℤ // y ∈ Ic}) (h : Fin d → {h : ℤ // h ∈ Ih}),
          w (y, h) = Pc y * ∏ j : Fin d, Ph (h j) := fun _ _ => rfl
      rw [Fintype.sum_prod_type]
      have hterm : ∀ (y : {y : ℤ // y ∈ Ic}) (h : Fin d → {h : ℤ // h ∈ Ih}),
          w (y, h) * (vS S (y, h)) ^ 2 =
            (Pc y * (y.1 : ℝ) ^ 2) * (∏ j : Fin d, Ph (h j)) +
            (Pc y * (y.1 : ℝ)) * (2 * ((∏ j : Fin d, Ph (h j)) * (rem h + lin h))) +
            Pc y * ((∏ j : Fin d, Ph (h j)) * (rem h + lin h) ^ 2) := by
        intro y h
        rw [hw_def y h, hvS_eq (y, h)]
        ring
      have hinner : ∀ y : {y : ℤ // y ∈ Ic},
          ∑ h : Fin d → {h : ℤ // h ∈ Ih}, w (y, h) * (vS S (y, h)) ^ 2 =
            Pc y * (y.1 : ℝ) ^ 2 +
            (Pc y * (y.1 : ℝ)) * (∑ h : Fin d → {h : ℤ // h ∈ Ih},
              2 * ((∏ j : Fin d, Ph (h j)) * (rem h + lin h))) +
            Pc y * (∑ h : Fin d → {h : ℤ // h ∈ Ih},
              (∏ j : Fin d, Ph (h j)) * (rem h + lin h) ^ 2) := by
        intro y
        calc ∑ h : Fin d → {h : ℤ // h ∈ Ih}, w (y, h) * (vS S (y, h)) ^ 2
            = ∑ h : Fin d → {h : ℤ // h ∈ Ih},
                ((Pc y * (y.1 : ℝ) ^ 2) * (∏ j : Fin d, Ph (h j)) +
                 (Pc y * (y.1 : ℝ)) * (2 * ((∏ j : Fin d, Ph (h j)) * (rem h + lin h))) +
                 Pc y * ((∏ j : Fin d, Ph (h j)) * (rem h + lin h) ^ 2)) :=
              Finset.sum_congr rfl fun h _ => hterm y h
          _ = (∑ h : Fin d → {h : ℤ // h ∈ Ih}, (Pc y * (y.1 : ℝ) ^ 2) * (∏ j : Fin d, Ph (h j))) +
              (∑ h : Fin d → {h : ℤ // h ∈ Ih},
                (Pc y * (y.1 : ℝ)) * (2 * ((∏ j : Fin d, Ph (h j)) * (rem h + lin h)))) +
              (∑ h : Fin d → {h : ℤ // h ∈ Ih},
                Pc y * ((∏ j : Fin d, Ph (h j)) * (rem h + lin h) ^ 2)) := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          _ = Pc y * (y.1 : ℝ) ^ 2 +
              (Pc y * (y.1 : ℝ)) * (∑ h : Fin d → {h : ℤ // h ∈ Ih},
                2 * ((∏ j : Fin d, Ph (h j)) * (rem h + lin h))) +
              Pc y * (∑ h : Fin d → {h : ℤ // h ∈ Ih},
                (∏ j : Fin d, Ph (h j)) * (rem h + lin h) ^ 2) := by
              rw [← Finset.mul_sum, hPh_prod_sum, mul_one, ← Finset.mul_sum, ← Finset.mul_sum,
                ← Finset.mul_sum]
      calc ∑ y : {y : ℤ // y ∈ Ic}, ∑ h : Fin d → {h : ℤ // h ∈ Ih},
            w (y, h) * (vS S (y, h)) ^ 2
          = ∑ y : {y : ℤ // y ∈ Ic},
              (Pc y * (y.1 : ℝ) ^ 2 +
               (Pc y * (y.1 : ℝ)) * (∑ h : Fin d → {h : ℤ // h ∈ Ih},
                 2 * ((∏ j : Fin d, Ph (h j)) * (rem h + lin h))) +
               Pc y * (∑ h : Fin d → {h : ℤ // h ∈ Ih},
                 (∏ j : Fin d, Ph (h j)) * (rem h + lin h) ^ 2)) :=
            Finset.sum_congr rfl fun y _ => hinner y
        _ = (∑ y : {y : ℤ // y ∈ Ic}, Pc y * (y.1 : ℝ) ^ 2) +
            (∑ y : {y : ℤ // y ∈ Ic}, Pc y * (y.1 : ℝ)) *
              (∑ h : Fin d → {h : ℤ // h ∈ Ih},
                2 * ((∏ j : Fin d, Ph (h j)) * (rem h + lin h))) +
            (∑ y : {y : ℤ // y ∈ Ic}, Pc y) *
              (∑ h : Fin d → {h : ℤ // h ∈ Ih},
                (∏ j : Fin d, Ph (h j)) * (rem h + lin h) ^ 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
        _ = E_c + ∑ h : Fin d → {h : ℤ // h ∈ Ih},
              (∏ j : Fin d, Ph (h j)) * (rem h + lin h) ^ 2 := by
            rw [hPc_sq, hPc_mean, zero_mul, add_zero, hPc_sum, one_mul]
    rw [hexpand]
    have hrem_sq : ∑ h : Fin d → {h : ℤ // h ∈ Ih},
        (∏ j : Fin d, Ph (h j)) * (rem h) ^ 2 ≤ 1 / 4 := by
      calc ∑ h : Fin d → {h : ℤ // h ∈ Ih}, (∏ j : Fin d, Ph (h j)) * (rem h) ^ 2
          ≤ ∑ h : Fin d → {h : ℤ // h ∈ Ih}, (∏ j : Fin d, Ph (h j)) * (1 / 4) := by
            refine Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left ?_
              (Finset.prod_nonneg fun j _ => hPh_nn (h j))
            have ⟨h0, h1⟩ := hrem_bounds h
            nlinarith
        _ = 1 / 4 := by rw [← Finset.sum_mul, hPh_prod_sum, one_mul]
    have hcross : ∑ h : Fin d → {h : ℤ // h ∈ Ih},
        (∏ j : Fin d, Ph (h j)) * (2 * rem h * lin h) ≤ (d : ℝ) / 2 * Real.sqrt E_h := by
      have hpt : ∀ h, 2 * rem h * lin h ≤ (1 / 2) * ∑ j : Fin d, |((h j).1 : ℝ)| := by
        intro h
        have ⟨h0, h1⟩ := hrem_bounds h
        have hlin_abs : lin h ≤ (1 / 2) * ∑ j : Fin d, |((h j).1 : ℝ)| := by
          dsimp only [lin]
          have : ∑ j : Fin d, eps j * ((h j).1 : ℝ) ≤ ∑ j : Fin d, |((h j).1 : ℝ)| := by
            refine Finset.sum_le_sum fun j _ => ?_
            calc eps j * ((h j).1 : ℝ) ≤ |eps j * ((h j).1 : ℝ)| := le_abs_self _
              _ = |((h j).1 : ℝ)| := by
                  rw [abs_mul]
                  have heps : |eps j| = 1 := by dsimp only [eps]; split_ifs <;> norm_num
                  rw [heps, one_mul]
          linarith
        have hsum_nn : 0 ≤ (1 / 2) * ∑ j : Fin d, |((h j).1 : ℝ)| :=
          mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        nlinarith
      calc ∑ h : Fin d → {h : ℤ // h ∈ Ih}, (∏ j : Fin d, Ph (h j)) * (2 * rem h * lin h)
          ≤ ∑ h : Fin d → {h : ℤ // h ∈ Ih},
              (∏ j : Fin d, Ph (h j)) * ((1 / 2) * ∑ j : Fin d, |((h j).1 : ℝ)|) :=
            Finset.sum_le_sum fun h _ =>
              mul_le_mul_of_nonneg_left (hpt h) (Finset.prod_nonneg fun j _ => hPh_nn (h j))
        _ = (1 / 2) * ∑ j : Fin d, ∑ h : Fin d → {h : ℤ // h ∈ Ih},
              (∏ k : Fin d, Ph (h k)) * |((h j).1 : ℝ)| := by
            rw [Finset.mul_sum]
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun h _ => by ring
        _ = (1 / 2) * ∑ _j : Fin d, ∑ u : {h : ℤ // h ∈ Ih}, Ph u * |(u.1 : ℝ)| := by
            congr 1
            refine Finset.sum_congr rfl fun j _ =>
              sum_prod_weight_one_factor Ph hPh_sum j (fun u => |(u.1 : ℝ)|)
        _ = (d : ℝ) / 2 * ∑ u : {h : ℤ // h ∈ Ih}, Ph u * |(u.1 : ℝ)| := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ (d : ℝ) / 2 * Real.sqrt E_h :=
            mul_le_mul_of_nonneg_left hPh_abs (by positivity)
    have hlin_sq : ∑ h : Fin d → {h : ℤ // h ∈ Ih},
        (∏ j : Fin d, Ph (h j)) * (lin h) ^ 2 = (d : ℝ) / 4 * E_h := by
      have hexp_lin : ∀ h, (∏ k : Fin d, Ph (h k)) * (lin h) ^ 2 =
          (1 / 4) * ∑ j : Fin d, ∑ l : Fin d,
            (eps j * eps l) * ((∏ k : Fin d, Ph (h k)) * (((h j).1 : ℝ) * ((h l).1 : ℝ))) := by
        intro h
        dsimp only [lin]
        rw [mul_pow, sq (∑ j : Fin d, eps j * ((h j).1 : ℝ)), Finset.sum_mul, Finset.mul_sum,
          Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
      have hinner : ∀ j : Fin d,
          ∑ l : Fin d, (eps j * eps l) * ∑ h : Fin d → {h : ℤ // h ∈ Ih},
            (∏ k : Fin d, Ph (h k)) * (((h j).1 : ℝ) * ((h l).1 : ℝ)) = E_h := by
        intro j
        rw [Finset.sum_eq_single j]
        · have heps2 : eps j * eps j = 1 := by dsimp only [eps]; split_ifs <;> norm_num
          rw [heps2, one_mul]
          simp_rw [← sq]
          rw [sum_prod_weight_one_factor Ph hPh_sum j (fun u => (u.1 : ℝ) ^ 2), hPh_sq]
        · intro l _ hlj
          rw [sum_prod_weight_two_factors Ph hPh_sum hlj.symm (fun u => (u.1 : ℝ)),
            hPh_mean, zero_pow (by norm_num), mul_zero]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      calc ∑ h : Fin d → {h : ℤ // h ∈ Ih}, (∏ j : Fin d, Ph (h j)) * (lin h) ^ 2
          = (1 / 4) * ∑ h : Fin d → {h : ℤ // h ∈ Ih}, ∑ j : Fin d, ∑ l : Fin d,
              (eps j * eps l) * ((∏ k : Fin d, Ph (h k)) * (((h j).1 : ℝ) * ((h l).1 : ℝ))) := by
            simp_rw [hexp_lin]; rw [← Finset.mul_sum]
        _ = (1 / 4) * ∑ j : Fin d, ∑ l : Fin d,
              (eps j * eps l) * ∑ h : Fin d → {h : ℤ // h ∈ Ih},
                (∏ k : Fin d, Ph (h k)) * (((h j).1 : ℝ) * ((h l).1 : ℝ)) := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => (Finset.mul_sum _ _ _).symm
        _ = (1 / 4) * ∑ _j : Fin d, E_h := by
            congr 1; exact Finset.sum_congr rfl fun j _ => hinner j
        _ = (d : ℝ) / 4 * E_h := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hsplit_sq : ∑ h : Fin d → {h : ℤ // h ∈ Ih},
        (∏ j : Fin d, Ph (h j)) * (rem h + lin h) ^ 2 =
        (∑ h : Fin d → {h : ℤ // h ∈ Ih}, (∏ j : Fin d, Ph (h j)) * (rem h) ^ 2) +
        (∑ h : Fin d → {h : ℤ // h ∈ Ih}, (∏ j : Fin d, Ph (h j)) * (2 * rem h * lin h)) +
        (∑ h : Fin d → {h : ℤ // h ∈ Ih}, (∏ j : Fin d, Ph (h j)) * (lin h) ^ 2) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h _ => by ring
    linarith
  · -- Log-likelihood expectation
    rw [Fintype.sum_prod_type]
    have hterm : ∀ (y : {y : ℤ // y ∈ Ic}) (h : Fin d → {h : ℤ // h ∈ Ih}),
        coordWeight σ_c σ_h (y, h) * coordAFun σ_c σ_h (y, h) =
        (Pc y * (y.1 : ℝ) ^ 2 / (2 * σ_c ^ 2)) * (∏ j : Fin d, Ph (h j)) +
        Pc y * ((∏ j : Fin d, Ph (h j)) * ∑ j : Fin d, (((h j).1 : ℝ) ^ 2) / (2 * σ_h ^ 2)) := by
      intro y h
      dsimp only [coordWeight, coordAFun, Pc, Ph]
      ring
    have hinner : ∀ y : {y : ℤ // y ∈ Ic},
        ∑ h : Fin d → {h : ℤ // h ∈ Ih}, coordWeight σ_c σ_h (y, h) * coordAFun σ_c σ_h (y, h) =
        Pc y * (y.1 : ℝ) ^ 2 / (2 * σ_c ^ 2) +
        Pc y * (∑ h : Fin d → {h : ℤ // h ∈ Ih},
          (∏ j : Fin d, Ph (h j)) * ∑ j : Fin d, (((h j).1 : ℝ) ^ 2) / (2 * σ_h ^ 2)) := by
      intro y
      calc ∑ h : Fin d → {h : ℤ // h ∈ Ih}, coordWeight σ_c σ_h (y, h) * coordAFun σ_c σ_h (y, h)
          = ∑ h : Fin d → {h : ℤ // h ∈ Ih},
              ((Pc y * (y.1 : ℝ) ^ 2 / (2 * σ_c ^ 2)) * (∏ j : Fin d, Ph (h j)) +
               Pc y * ((∏ j : Fin d, Ph (h j)) * ∑ j : Fin d, (((h j).1 : ℝ) ^ 2) / (2 * σ_h ^ 2))) :=
            Finset.sum_congr rfl fun h _ => hterm y h
        _ = (∑ h : Fin d → {h : ℤ // h ∈ Ih},
              (Pc y * (y.1 : ℝ) ^ 2 / (2 * σ_c ^ 2)) * (∏ j : Fin d, Ph (h j))) +
            (∑ h : Fin d → {h : ℤ // h ∈ Ih},
              Pc y * ((∏ j : Fin d, Ph (h j)) * ∑ j : Fin d, (((h j).1 : ℝ) ^ 2) / (2 * σ_h ^ 2))) :=
            Finset.sum_add_distrib
        _ = Pc y * (y.1 : ℝ) ^ 2 / (2 * σ_c ^ 2) +
            Pc y * (∑ h : Fin d → {h : ℤ // h ∈ Ih},
              (∏ j : Fin d, Ph (h j)) * ∑ j : Fin d, (((h j).1 : ℝ) ^ 2) / (2 * σ_h ^ 2)) := by
            rw [← Finset.mul_sum, hPh_prod_sum, mul_one, ← Finset.mul_sum]
    have houter :
        ∑ y : {y : ℤ // y ∈ Ic}, ∑ h : Fin d → {h : ℤ // h ∈ Ih},
          coordWeight σ_c σ_h (y, h) * coordAFun σ_c σ_h (y, h) =
        (∑ y : {y : ℤ // y ∈ Ic}, Pc y * (y.1 : ℝ) ^ 2 / (2 * σ_c ^ 2)) +
        (∑ h : Fin d → {h : ℤ // h ∈ Ih},
          (∏ j : Fin d, Ph (h j)) * ∑ j : Fin d, (((h j).1 : ℝ) ^ 2) / (2 * σ_h ^ 2)) := by
      calc ∑ y : {y : ℤ // y ∈ Ic}, ∑ h : Fin d → {h : ℤ // h ∈ Ih},
            coordWeight σ_c σ_h (y, h) * coordAFun σ_c σ_h (y, h)
          = ∑ y : {y : ℤ // y ∈ Ic},
              (Pc y * (y.1 : ℝ) ^ 2 / (2 * σ_c ^ 2) +
               Pc y * (∑ h : Fin d → {h : ℤ // h ∈ Ih},
                 (∏ j : Fin d, Ph (h j)) * ∑ j : Fin d, (((h j).1 : ℝ) ^ 2) / (2 * σ_h ^ 2))) :=
            Finset.sum_congr rfl fun y _ => hinner y
        _ = (∑ y : {y : ℤ // y ∈ Ic}, Pc y * (y.1 : ℝ) ^ 2 / (2 * σ_c ^ 2)) +
            (∑ y : {y : ℤ // y ∈ Ic}, Pc y) *
              (∑ h : Fin d → {h : ℤ // h ∈ Ih},
                (∏ j : Fin d, Ph (h j)) * ∑ j : Fin d, (((h j).1 : ℝ) ^ 2) / (2 * σ_h ^ 2)) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        _ = (∑ y : {y : ℤ // y ∈ Ic}, Pc y * (y.1 : ℝ) ^ 2 / (2 * σ_c ^ 2)) +
            (∑ h : Fin d → {h : ℤ // h ∈ Ih},
              (∏ j : Fin d, Ph (h j)) * ∑ j : Fin d, (((h j).1 : ℝ) ^ 2) / (2 * σ_h ^ 2)) := by
            rw [hPc_sum, one_mul]
    rw [houter]
    have hpart1 : ∑ y : {y : ℤ // y ∈ Ic}, Pc y * (y.1 : ℝ) ^ 2 / (2 * σ_c ^ 2) =
        E_c / (2 * σ_c ^ 2) := by
      rw [← Finset.sum_div, hPc_sq]
    have hpart2 : ∑ h : Fin d → {h : ℤ // h ∈ Ih},
        (∏ k : Fin d, Ph (h k)) * ∑ j : Fin d, (((h j).1 : ℝ) ^ 2) / (2 * σ_h ^ 2) =
        (d : ℝ) * E_h / (2 * σ_h ^ 2) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hcoord : ∀ j : Fin d,
          ∑ h : Fin d → {h : ℤ // h ∈ Ih},
            (∏ k : Fin d, Ph (h k)) * ((((h j).1 : ℝ) ^ 2) / (2 * σ_h ^ 2)) =
          E_h / (2 * σ_h ^ 2) := by
        intro j
        rw [sum_prod_weight_one_factor Ph hPh_sum j (fun u => ((u.1 : ℝ) ^ 2) / (2 * σ_h ^ 2))]
        have : ∑ u : {h : ℤ // h ∈ Ih}, Ph u * ((u.1 : ℝ) ^ 2 / (2 * σ_h ^ 2)) =
            (∑ u : {h : ℤ // h ∈ Ih}, Ph u * (u.1 : ℝ) ^ 2) / (2 * σ_h ^ 2) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun u _ => by ring
        rw [this, hPh_sq]
      simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hpart1, hpart2]

/-! ### Part 6: Parameter setup, Chebyshev typicality, and main cube-counting theorem -/

private lemma exists_ball_params {d : ℕ} (_hd : 3 ≤ d) {q : ℝ} (hq0 : 0 < q)
    (hq_lt : q < (4 : ℝ) ^ d / ((d : ℝ) + 1) ^ (d + 1)) :
    ∃ (ρ ρ' η ε γ q₁ : ℝ),
      0 < ρ ∧ ρ < 1 ∧ 0 < ρ' ∧ ρ' < ρ ∧
      0 < η ∧ η < 1 / 4 ∧ 0 < ε ∧ ε < 1 / 4 ∧
      0 < γ ∧ γ < 1 / 4 ∧ γ ≤ η / 2 ∧ γ ≤ ε / 4 ∧ γ ≤ (ρ - ρ') / (4 * ρ') ∧
      q < q₁ ∧
      q₁ ≤ (ρ') ^ (d + 1) * (1 - η) ^ (2 * (d + 1)) * Real.exp (-(ε * ((d : ℝ) + 1))) *
        ((4 : ℝ) ^ d / ((d : ℝ) + 1) ^ (d + 1)) := by
  let Cd : ℝ := (4 : ℝ) ^ d / ((d : ℝ) + 1) ^ (d + 1)
  have hCd_pos : 0 < Cd := by dsimp only [Cd]; positivity
  have hratio_pos : 0 < q / Cd := div_pos hq0 hCd_pos
  have hratio_lt : q / Cd < 1 := (div_lt_one hCd_pos).mpr hq_lt
  let r₀ : ℝ := (q / Cd) ^ ((1 : ℝ) / ((d : ℝ) + 1))
  have hr0_pos : 0 < r₀ := Real.rpow_pos_of_pos hratio_pos _
  have hr0_lt : r₀ < 1 := Real.rpow_lt_one hratio_pos.le hratio_lt (by positivity)
  have hr0_pow : r₀ ^ (d + 1) = q / Cd := by
    dsimp only [r₀]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hratio_pos.le]
    have hexp : (1 : ℝ) / ((d : ℝ) + 1) * ((d + 1 : ℕ) : ℝ) = 1 := by
      push_cast
      field_simp [show (d : ℝ) + 1 ≠ 0 by positivity]
    rw [hexp, Real.rpow_one]
  let δ : ℝ := (1 - r₀) / 4
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  let ρ : ℝ := r₀ + 3 * δ
  let ρ' : ℝ := r₀ + 2 * δ
  let t : ℝ := r₀ + δ
  have hρ_pos : 0 < ρ := by dsimp only [ρ, δ]; linarith
  have hρ_lt : ρ < 1 := by dsimp only [ρ, δ]; linarith
  have hρ'_pos : 0 < ρ' := by dsimp only [ρ', δ]; linarith
  have hρ'_lt : ρ' < ρ := by dsimp only [ρ, ρ']; linarith
  have ht_gt : r₀ < t := by dsimp only [t]; linarith
  have ht_lt : t < ρ' := by dsimp only [t, ρ']; linarith
  let u : ℝ := 1 - t / ρ'
  have hu_pos : 0 < u := by
    dsimp only [u]
    have : t / ρ' < 1 := (div_lt_one hρ'_pos).mpr ht_lt
    linarith
  have hu_lt : u < 1 := by
    dsimp only [u]
    have : 0 < t / ρ' := div_pos (by linarith) hρ'_pos
    linarith
  let η : ℝ := u / 4
  let ε : ℝ := u / 4
  let γ : ℝ := min (min (η / 2) (ε / 4)) ((ρ - ρ') / (4 * ρ'))
  let q₁ : ℝ := t ^ (d + 1) * Cd
  have hη_pos : 0 < η := by dsimp only [η]; linarith
  have hη_lt : η < 1 / 4 := by dsimp only [η]; linarith
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  have hε_lt : ε < 1 / 4 := by dsimp only [ε]; linarith
  have hγ_pos : 0 < γ := by
    dsimp only [γ]
    refine lt_min (lt_min (by linarith) (by linarith)) (div_pos (by linarith) (by positivity))
  have hγ_η : γ ≤ η / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hγ_ε : γ ≤ ε / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hγ_δ : γ ≤ (ρ - ρ') / (4 * ρ') := min_le_right _ _
  have hγ_lt : γ < 1 / 4 := by linarith
  have hq_lt_q1 : q < q₁ := by
    dsimp only [q₁]
    have hpow : r₀ ^ (d + 1) < t ^ (d + 1) :=
      pow_lt_pow_left₀ ht_gt hr0_pos.le (Nat.succ_ne_zero d)
    have hmul : r₀ ^ (d + 1) * Cd < t ^ (d + 1) * Cd := mul_lt_mul_of_pos_right hpow hCd_pos
    rw [hr0_pow, div_mul_cancel₀ _ hCd_pos.ne'] at hmul
    exact hmul
  have hbase_le : t ≤ ρ' * (1 - η) ^ 2 * Real.exp (-ε) := by
    have hexp : 1 - ε ≤ Real.exp (-ε) := by linarith [Real.add_one_le_exp (-ε)]
    have hsq : 1 - 2 * η ≤ (1 - η) ^ 2 := by nlinarith
    have hprod : 1 - u ≤ (1 - η) ^ 2 * Real.exp (-ε) := by
      have h1 : (1 - 2 * η) * (1 - ε) ≤ (1 - η) ^ 2 * Real.exp (-ε) :=
        mul_le_mul hsq hexp (by linarith) (by positivity)
      have h2 : 1 - u ≤ (1 - 2 * η) * (1 - ε) := by
        dsimp only [η, ε]
        nlinarith
      linarith
    have hmul := mul_le_mul_of_nonneg_left hprod hρ'_pos.le
    have hlhs : ρ' * (1 - u) = t := by
      dsimp only [u]
      field_simp [hρ'_pos.ne']
      ring
    linarith
  have hq1_le :
      q₁ ≤ (ρ') ^ (d + 1) * (1 - η) ^ (2 * (d + 1)) * Real.exp (-(ε * ((d : ℝ) + 1))) * Cd := by
    dsimp only [q₁]
    have hpow := pow_le_pow_left₀ (by linarith : 0 ≤ t) hbase_le (d + 1)
    have hrhs_eq :
        (ρ' * (1 - η) ^ 2 * Real.exp (-ε)) ^ (d + 1) =
          (ρ') ^ (d + 1) * (1 - η) ^ (2 * (d + 1)) * Real.exp (-(ε * ((d : ℝ) + 1))) := by
      rw [mul_pow, mul_pow, ← pow_mul, ← Real.exp_nat_mul]
      congr 1
      congr 1
      push_cast
      ring
    rw [hrhs_eq] at hpow
    exact mul_le_mul_of_nonneg_right hpow hCd_pos.le
  exact ⟨ρ, ρ', η, ε, γ, q₁, hρ_pos, hρ_lt, hρ'_pos, hρ'_lt, hη_pos, hη_lt, hε_pos, hε_lt,
    hγ_pos, hγ_lt, hγ_η, hγ_ε, hγ_δ, hq_lt_q1, hq1_le⟩

private lemma good_event_prob_ge_half {d M_c M_h : ℕ} {σ_c σ_h R_ball A_thr gap_b gap_a : ℝ}
    (hσc : 0 < σ_c) (hσh : 0 < σ_h) (hgb : 0 < gap_b) (hga : 0 < gap_a)
    (hv_exp : ∀ S : Finset (Fin d),
      ∑ ω : CoordSpace d M_c M_h, coordWeight σ_c σ_h ω * (coordVS S ω) ^ 2 ≤ R_ball - gap_b)
    (ha_exp :
      A_thr + gap_a ≤ ∑ ω : CoordSpace d M_c M_h, coordWeight σ_c σ_h ω * coordAFun σ_c σ_h ω) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      let W : (Fin (2 * n) → CoordSpace d M_c M_h) → ℝ :=
        fun x => ∏ i : Fin (2 * n), coordWeight σ_c σ_h (x i)
      let E : Finset (Fin (2 * n) → CoordSpace d M_c M_h) := Finset.univ.filter fun x =>
        (∀ S : Finset (Fin d), ∑ i : Fin (2 * n), (coordVS S (x i)) ^ 2 ≤ 2 * (n : ℝ) * R_ball) ∧
        2 * (n : ℝ) * A_thr ≤ ∑ i : Fin (2 * n), coordAFun σ_c σ_h (x i)
      1 / 2 ≤ ∑ x ∈ E, W x := by
  classical
  let Ω := CoordSpace d M_c M_h
  let w : Ω → ℝ := coordWeight σ_c σ_h
  let vS : Finset (Fin d) → Ω → ℝ := coordVS
  let aFun : Ω → ℝ := coordAFun σ_c σ_h
  obtain ⟨hw_nn, hw_sum, _, _⟩ :=
    single_coord_expectations (d := d) (M_c := M_c) (M_h := M_h) hσc hσh
  let B_v : ℝ := ((M_c : ℝ) + 2 * (d : ℝ) * (M_h : ℝ)) ^ 2
  have hvS_bound : ∀ (S : Finset (Fin d)) (ω : Ω), |(vS S ω) ^ 2| ≤ B_v := by
    intro S ω
    rw [abs_of_nonneg (sq_nonneg _)]
    have hy_na : ω.1.1.natAbs ≤ M_c := by
      have hm := Finset.mem_Icc.mp ω.1.2; omega
    have hh_na : ∀ j : Fin d, (ω.2 j).1.natAbs ≤ M_h := fun j => by
      have hm := Finset.mem_Icc.mp (ω.2 j).2; omega
    have hsum_all_na : (∑ j : Fin d, (ω.2 j).1).natAbs ≤ d * M_h := by
      calc (∑ j : Fin d, (ω.2 j).1).natAbs
          ≤ ∑ j : Fin d, (ω.2 j).1.natAbs := Int.natAbs_sum_le _ _
        _ ≤ ∑ _j : Fin d, M_h := Finset.sum_le_sum fun j _ => hh_na j
        _ = d * M_h := by simp
    have hdiv_na : ((∑ j : Fin d, (ω.2 j).1) / 2).natAbs ≤ d * M_h := by omega
    have hsum_S_na : (∑ j ∈ S, (ω.2 j).1).natAbs ≤ d * M_h := by
      calc (∑ j ∈ S, (ω.2 j).1).natAbs
          ≤ ∑ j ∈ S, (ω.2 j).1.natAbs := Int.natAbs_sum_le _ _
        _ ≤ ∑ _j ∈ S, M_h := Finset.sum_le_sum fun j _ => hh_na j
        _ = S.card * M_h := by simp
        _ ≤ d * M_h := Nat.mul_le_mul_right M_h
            (le_trans (card_le_card (subset_univ S)) (by simp))
    have hv_na : (ω.1.1 - (∑ j : Fin d, (ω.2 j).1) / 2 + ∑ j ∈ S, (ω.2 j).1).natAbs ≤
        M_c + 2 * (d * M_h) := by
      have h1 := Int.natAbs_add_le (ω.1.1 - (∑ j : Fin d, (ω.2 j).1) / 2) (∑ j ∈ S, (ω.2 j).1)
      have h2 := Int.natAbs_sub_le ω.1.1 ((∑ j : Fin d, (ω.2 j).1) / 2)
      omega
    have hsq_Z : (ω.1.1 - (∑ j : Fin d, (ω.2 j).1) / 2 + ∑ j ∈ S, (ω.2 j).1) ^ 2 ≤
        ((M_c + 2 * (d * M_h) : ℕ) : ℤ) ^ 2 := by
      rw [← Int.natAbs_sq]
      exact_mod_cast Nat.pow_le_pow_left hv_na 2
    have hsq_R : (vS S ω) ^ 2 ≤ (((M_c + 2 * (d * M_h) : ℕ) : ℝ)) ^ 2 := by
      dsimp only [vS, coordVS]
      exact_mod_cast hsq_Z
    push_cast at hsq_R
    dsimp only [B_v]
    linarith
  let B_a : ℝ := (M_c : ℝ) ^ 2 / (2 * σ_c ^ 2) + (d : ℝ) * (M_h : ℝ) ^ 2 / (2 * σ_h ^ 2)
  have ha_bound : ∀ ω : Ω, |aFun ω| ≤ B_a := by
    intro ω
    have hann : 0 ≤ aFun ω := by
      dsimp only [aFun, coordAFun]
      exact add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
    rw [abs_of_nonneg hann]
    dsimp only [aFun, coordAFun, B_a]
    have hy_sq : (ω.1.1 : ℝ) ^ 2 ≤ (M_c : ℝ) ^ 2 := by
      have hm := Finset.mem_Icc.mp ω.1.2
      have hna : ω.1.1.natAbs ≤ M_c := by omega
      have hZ : ω.1.1 ^ 2 ≤ (M_c : ℤ) ^ 2 := by
        rw [← Int.natAbs_sq]; exact_mod_cast Nat.pow_le_pow_left hna 2
      exact_mod_cast hZ
    have hh_sq : ∀ j : Fin d, ((ω.2 j).1 : ℝ) ^ 2 ≤ (M_h : ℝ) ^ 2 := fun j => by
      have hm := Finset.mem_Icc.mp (ω.2 j).2
      have hna : (ω.2 j).1.natAbs ≤ M_h := by omega
      have hZ : (ω.2 j).1 ^ 2 ≤ (M_h : ℤ) ^ 2 := by
        rw [← Int.natAbs_sq]; exact_mod_cast Nat.pow_le_pow_left hna 2
      exact_mod_cast hZ
    have h1 : (ω.1.1 : ℝ) ^ 2 / (2 * σ_c ^ 2) ≤ (M_c : ℝ) ^ 2 / (2 * σ_c ^ 2) :=
      div_le_div_of_nonneg_right hy_sq (by positivity)
    have h2 : ∑ j : Fin d, ((ω.2 j).1 : ℝ) ^ 2 / (2 * σ_h ^ 2) ≤
        (d : ℝ) * (M_h : ℝ) ^ 2 / (2 * σ_h ^ 2) := by
      calc ∑ j : Fin d, ((ω.2 j).1 : ℝ) ^ 2 / (2 * σ_h ^ 2)
          ≤ ∑ _j : Fin d, (M_h : ℝ) ^ 2 / (2 * σ_h ^ 2) :=
            Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_right (hh_sq j) (by positivity)
        _ = (d : ℝ) * (M_h : ℝ) ^ 2 / (2 * σ_h ^ 2) := by simp; ring
    linarith
  let K_tot : ℝ := (2 ^ d + 1 : ℕ)
  have hK_pos : 0 < K_tot := by dsimp only [K_tot]; positivity
  let N1 : ℕ := Nat.ceil (4 * K_tot * B_v ^ 2 / gap_b ^ 2) + 1
  let N2 : ℕ := Nat.ceil (4 * K_tot * B_a ^ 2 / gap_a ^ 2) + 1
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have hn1 : N1 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N2 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := le_trans (Nat.le_add_left 1 _) hn1
    exact_mod_cast (show 0 < n by omega)
  dsimp only
  let W : (Fin (2 * n) → Ω) → ℝ := fun x => ∏ i : Fin (2 * n), w (x i)
  have hW_nn : ∀ x, 0 ≤ W x := fun x => Finset.prod_nonneg fun i _ => hw_nn (x i)
  have hW_sum : ∑ x : Fin (2 * n) → Ω, W x = 1 := by
    dsimp only [W]
    rw [← Fintype.prod_sum (fun (_ : Fin (2 * n)) (ω : Ω) => w ω)]
    exact Finset.prod_eq_one fun _ _ => hw_sum
  let E : Finset (Fin (2 * n) → Ω) := Finset.univ.filter fun x =>
    (∀ S : Finset (Fin d), ∑ i : Fin (2 * n), (vS S (x i)) ^ 2 ≤ 2 * (n : ℝ) * R_ball) ∧
    2 * (n : ℝ) * A_thr ≤ ∑ i : Fin (2 * n), aFun (x i)
  let BadBall : Finset (Fin d) → Finset (Fin (2 * n) → Ω) := fun S =>
    Finset.univ.filter fun x => 2 * (n : ℝ) * R_ball < ∑ i : Fin (2 * n), (vS S (x i)) ^ 2
  let BadA : Finset (Fin (2 * n) → Ω) :=
    Finset.univ.filter fun x => ∑ i : Fin (2 * n), aFun (x i) < 2 * (n : ℝ) * A_thr
  have hBadBall_prob : ∀ S : Finset (Fin d), ∑ x ∈ BadBall S, W x ≤ 1 / (2 * K_tot) := by
    intro S
    let t_b : ℝ := 2 * (n : ℝ) * gap_b
    have htb_pos : 0 < t_b := by dsimp only [t_b]; positivity
    let μ_S : ℝ := ∑ ω : Ω, w ω * (vS S ω) ^ 2
    have hsub : BadBall S ⊆ Finset.univ.filter (fun x : Fin (2 * n) → Ω =>
        t_b < |∑ i : Fin (2 * n), (vS S (x i)) ^ 2 - ((2 * n : ℕ) : ℝ) * μ_S|) := by
      intro x hx
      have hgt := (mem_filter.mp hx).2
      refine mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have h1 : ((2 * n : ℕ) : ℝ) * μ_S ≤ 2 * (n : ℝ) * (R_ball - gap_b) := by
        push_cast
        exact mul_le_mul_of_nonneg_left (hv_exp S) (by positivity)
      have hdiff : t_b < ∑ i : Fin (2 * n), (vS S (x i)) ^ 2 - ((2 * n : ℕ) : ℝ) * μ_S := by
        dsimp only [t_b]; linarith
      exact lt_of_lt_of_le hdiff (le_abs_self _)
    have hcheb := finite_product_chebyshev w hw_nn hw_sum (fun ω => (vS S ω) ^ 2)
      (hvS_bound S) (2 * n) htb_pos
    have hsum_le : ∑ x ∈ BadBall S, W x ≤ 4 * ((2 * n : ℕ) : ℝ) * B_v ^ 2 / t_b ^ 2 :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hW_nn x)) hcheb
    have hsimp : 4 * ((2 * n : ℕ) : ℝ) * B_v ^ 2 / t_b ^ 2 = 2 * B_v ^ 2 / ((n : ℝ) * gap_b ^ 2) := by
      dsimp only [t_b]; push_cast; field_simp [hn_pos.ne', hgb.ne']; ring
    rw [hsimp] at hsum_le
    have hn_ge_N1 : 4 * K_tot * B_v ^ 2 / gap_b ^ 2 ≤ (n : ℝ) := by
      have h1 := Nat.le_ceil (4 * K_tot * B_v ^ 2 / gap_b ^ 2)
      have h2 : ((Nat.ceil (4 * K_tot * B_v ^ 2 / gap_b ^ 2) : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by
        exact_mod_cast hn1
      linarith
    have hfin : 2 * B_v ^ 2 / ((n : ℝ) * gap_b ^ 2) ≤ 1 / (2 * K_tot) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right hn_ge_N1 (sq_nonneg gap_b)
      have hcancel : 4 * K_tot * B_v ^ 2 / gap_b ^ 2 * gap_b ^ 2 = 4 * K_tot * B_v ^ 2 := by
        field_simp [hgb.ne']
      linarith
    linarith
  have hBadA_prob : ∑ x ∈ BadA, W x ≤ 1 / (2 * K_tot) := by
    let t_a : ℝ := 2 * (n : ℝ) * gap_a
    have hta_pos : 0 < t_a := by dsimp only [t_a]; positivity
    let μ_a : ℝ := ∑ ω : Ω, w ω * aFun ω
    have hsub : BadA ⊆ Finset.univ.filter (fun x : Fin (2 * n) → Ω =>
        t_a < |∑ i : Fin (2 * n), aFun (x i) - ((2 * n : ℕ) : ℝ) * μ_a|) := by
      intro x hx
      have hlt := (mem_filter.mp hx).2
      refine mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have h1 : 2 * (n : ℝ) * (A_thr + gap_a) ≤ ((2 * n : ℕ) : ℝ) * μ_a := by
        push_cast
        exact mul_le_mul_of_nonneg_left ha_exp (by positivity)
      have hdiff : t_a < ((2 * n : ℕ) : ℝ) * μ_a - ∑ i : Fin (2 * n), aFun (x i) := by
        dsimp only [t_a]; linarith
      have habs : ((2 * n : ℕ) : ℝ) * μ_a - ∑ i : Fin (2 * n), aFun (x i) ≤
          |∑ i : Fin (2 * n), aFun (x i) - ((2 * n : ℕ) : ℝ) * μ_a| := by
        rw [abs_sub_comm]; exact le_abs_self _
      linarith
    have hcheb := finite_product_chebyshev w hw_nn hw_sum aFun ha_bound (2 * n) hta_pos
    have hsum_le : ∑ x ∈ BadA, W x ≤ 4 * ((2 * n : ℕ) : ℝ) * B_a ^ 2 / t_a ^ 2 :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hW_nn x)) hcheb
    have hsimp : 4 * ((2 * n : ℕ) : ℝ) * B_a ^ 2 / t_a ^ 2 = 2 * B_a ^ 2 / ((n : ℝ) * gap_a ^ 2) := by
      dsimp only [t_a]; push_cast; field_simp [hn_pos.ne', hga.ne']; ring
    rw [hsimp] at hsum_le
    have hn_ge_N2 : 4 * K_tot * B_a ^ 2 / gap_a ^ 2 ≤ (n : ℝ) := by
      have h1 := Nat.le_ceil (4 * K_tot * B_a ^ 2 / gap_a ^ 2)
      have h2 : ((Nat.ceil (4 * K_tot * B_a ^ 2 / gap_a ^ 2) : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by
        exact_mod_cast hn2
      linarith
    have hfin : 2 * B_a ^ 2 / ((n : ℝ) * gap_a ^ 2) ≤ 1 / (2 * K_tot) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right hn_ge_N2 (sq_nonneg gap_a)
      have hcancel : 4 * K_tot * B_a ^ 2 / gap_a ^ 2 * gap_a ^ 2 = 4 * K_tot * B_a ^ 2 := by
        field_simp [hga.ne']
      linarith
    linarith
  let BadAll : Finset (Fin (2 * n) → Ω) :=
    BadA ∪ (Finset.univ : Finset (Finset (Fin d))).biUnion BadBall
  have hcover : (Finset.univ : Finset (Fin (2 * n) → Ω)) ⊆ E ∪ BadAll := by
    intro x _
    by_cases hE : x ∈ E
    · exact mem_union_left _ hE
    · refine mem_union_right _ ?_
      simp only [E, mem_filter, Finset.mem_univ, true_and, not_and_or, not_forall, not_le] at hE
      rcases hE with ⟨S, hS⟩ | hA
      · exact mem_union_right _
          (mem_biUnion.mpr ⟨S, Finset.mem_univ S, mem_filter.mpr ⟨Finset.mem_univ _, hS⟩⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨Finset.mem_univ _, hA⟩)
  have hsum_BadAll : ∑ x ∈ BadAll, W x ≤ 1 / 2 := by
    calc ∑ x ∈ BadAll, W x
        ≤ (∑ x ∈ BadA, W x) + ∑ x ∈ (Finset.univ : Finset (Finset (Fin d))).biUnion BadBall, W x :=
          sum_union_le_of_nonneg hW_nn _ _
      _ ≤ (∑ x ∈ BadA, W x) + ∑ S : Finset (Fin d), ∑ x ∈ BadBall S, W x := by
          gcongr
          exact sum_biUnion_le_of_nonneg hW_nn _ _
      _ ≤ 1 / (2 * K_tot) + ∑ _S : Finset (Fin d), (1 / (2 * K_tot)) := by
          gcongr
          exact hBadBall_prob _
      _ = ((1 : ℝ) + ((Finset.univ : Finset (Finset (Fin d))).card : ℝ)) * (1 / (2 * K_tot)) := by
          simp [Finset.sum_const]; ring
      _ = 1 / 2 := by
          have hcard : (Finset.univ : Finset (Finset (Fin d))).card = 2 ^ d := by
            rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
          rw [hcard]
          dsimp only [K_tot]
          push_cast
          field_simp [hK_pos.ne']
          ring
  have h1 : 1 ≤ (∑ x ∈ E, W x) + ∑ x ∈ BadAll, W x := by
    rw [← hW_sum]
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hcover (fun x _ _ => hW_nn x))
      (sum_union_le_of_nonneg hW_nn _ _)
  linarith

private lemma count_good_cubes_from_E {d M_c M_h p n : ℕ} [Fact p.Prime]
    (hd : 1 ≤ d) (hnonwrap : 2 * (M_c + d * M_h) < p)
    {σ_c σ_h ρ ε : ℝ} (hZc_pos : 0 < discGaussZ σ_c M_c) (hZh_pos : 0 < discGaussZ σ_h M_h) :
    let W : (Fin (2 * n) → CoordSpace d M_c M_h) → ℝ :=
      fun x => ∏ i : Fin (2 * n), coordWeight σ_c σ_h (x i)
    let E : Finset (Fin (2 * n) → CoordSpace d M_c M_h) := Finset.univ.filter fun x =>
      (∀ S : Finset (Fin d), ∑ i : Fin (2 * n), (coordVS S (x i)) ^ 2 ≤
        2 * (n : ℝ) * ((p : ℝ) * ρ / (2 * Real.pi * Real.exp 1))) ∧
      2 * (n : ℝ) * ((1 - ε) * ((d : ℝ) + 1) / 2) ≤ ∑ i : Fin (2 * n), coordAFun σ_c σ_h (x i)
    1 / 2 ≤ ∑ x ∈ E, W x →
    let Wz := Fin (2 * n) → ZMod p
    let ball := fun w : Wz => (∑ i, ((min (w i).val (p - (w i).val) : ℕ) : ℝ) ^ 2) ≤
      2 * (n : ℝ) * p * ρ / (2 * Real.pi * Real.exp 1)
    let good := fun z : Wz × (Fin d → Wz) => ∀ S : Finset (Fin d), ball (z.1 + ∑ i ∈ S, z.2 i)
    (1 / 2) * (discGaussZ σ_c M_c ^ 2 * discGaussZ σ_h M_h ^ (2 * d) *
      Real.exp ((1 - ε) * ((d : ℝ) + 1))) ^ n ≤ (((Finset.univ.filter good).card : ℕ) : ℝ) := by
  classical
  intro W E hE_prob Wz ball good
  let Ω := CoordSpace d M_c M_h
  have hW_formula : ∀ x : Fin (2 * n) → Ω,
      W x = (discGaussZ σ_c M_c ^ (2 * n) * discGaussZ σ_h M_h ^ (2 * d * n))⁻¹ *
        Real.exp (-(∑ i : Fin (2 * n), coordAFun σ_c σ_h (x i))) := by
    intro x
    dsimp only [W, coordWeight, coordAFun]
    have hprod_split : ∀ i : Fin (2 * n),
        Real.exp (-((x i).1.1 : ℝ) ^ 2 / (2 * σ_c ^ 2)) / discGaussZ σ_c M_c *
          ∏ j : Fin d, (Real.exp (-(((x i).2 j).1 : ℝ) ^ 2 / (2 * σ_h ^ 2)) / discGaussZ σ_h M_h) =
        (discGaussZ σ_c M_c * discGaussZ σ_h M_h ^ d)⁻¹ *
          Real.exp (-(((x i).1.1 : ℝ) ^ 2 / (2 * σ_c ^ 2) +
            ∑ j : Fin d, (((x i).2 j).1 : ℝ) ^ 2 / (2 * σ_h ^ 2))) := by
      intro i
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_sum]
      have hexp :
          Real.exp (-((x i).1.1 : ℝ) ^ 2 / (2 * σ_c ^ 2)) *
            Real.exp (∑ j : Fin d, -(((x i).2 j).1 : ℝ) ^ 2 / (2 * σ_h ^ 2)) =
          Real.exp (-(((x i).1.1 : ℝ) ^ 2 / (2 * σ_c ^ 2) +
            ∑ j : Fin d, (((x i).2 j).1 : ℝ) ^ 2 / (2 * σ_h ^ 2))) := by
        rw [← Real.exp_add]
        congr 1
        rw [neg_div]
        have hsum_neg : ∑ j : Fin d, -(((x i).2 j).1 : ℝ) ^ 2 / (2 * σ_h ^ 2) =
            -(∑ j : Fin d, (((x i).2 j).1 : ℝ) ^ 2 / (2 * σ_h ^ 2)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => neg_div _ _
        rw [hsum_neg]
        ring
      rw [div_mul_div_comm, hexp, div_eq_inv_mul]
    simp_rw [hprod_split, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← Real.exp_sum, Finset.sum_neg_distrib]
    congr 1
    rw [inv_pow, mul_pow, ← pow_mul]
    congr 1; congr 1; congr 1; ring
  have hE_card_ge :
      (1 / 2) * (discGaussZ σ_c M_c ^ 2 * discGaussZ σ_h M_h ^ (2 * d) *
        Real.exp ((1 - ε) * ((d : ℝ) + 1))) ^ n ≤ (E.card : ℝ) := by
    have hupper : ∑ x ∈ E, W x ≤
        (E.card : ℝ) * ((discGaussZ σ_c M_c ^ (2 * n) * discGaussZ σ_h M_h ^ (2 * d * n))⁻¹ *
          Real.exp (-((1 - ε) * ((d : ℝ) + 1) * (n : ℝ)))) := by
      calc ∑ x ∈ E, W x
          ≤ ∑ _x ∈ E, ((discGaussZ σ_c M_c ^ (2 * n) * discGaussZ σ_h M_h ^ (2 * d * n))⁻¹ *
              Real.exp (-((1 - ε) * ((d : ℝ) + 1) * (n : ℝ)))) := by
            refine Finset.sum_le_sum fun x hx => ?_
            rw [hW_formula x]
            have ha_ge : (1 - ε) * ((d : ℝ) + 1) * (n : ℝ) ≤
                ∑ i : Fin (2 * n), coordAFun σ_c σ_h (x i) := by
              have h := (mem_filter.mp hx).2.2; linarith
            gcongr
        _ = (E.card : ℝ) * ((discGaussZ σ_c M_c ^ (2 * n) * discGaussZ σ_h M_h ^ (2 * d * n))⁻¹ *
              Real.exp (-((1 - ε) * ((d : ℝ) + 1) * (n : ℝ)))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    set A_z : ℝ := discGaussZ σ_c M_c ^ (2 * n) * discGaussZ σ_h M_h ^ (2 * d * n)
    set B_e : ℝ := Real.exp ((1 - ε) * ((d : ℝ) + 1) * (n : ℝ))
    have hA_pos : 0 < A_z := by dsimp only [A_z]; positivity
    have hB_pos : 0 < B_e := by dsimp only [B_e]; positivity
    have hmul := mul_le_mul_of_nonneg_right (le_trans hE_prob hupper) (mul_pos hA_pos hB_pos).le
    have hcancel :
        (E.card : ℝ) * (A_z⁻¹ * Real.exp (-((1 - ε) * ((d : ℝ) + 1) * (n : ℝ)))) * (A_z * B_e) =
          (E.card : ℝ) := by
      rw [Real.exp_neg]
      change (E.card : ℝ) * (A_z⁻¹ * B_e⁻¹) * (A_z * B_e) = (E.card : ℝ)
      field_simp [hA_pos.ne', hB_pos.ne']
    have hpow_eq :
        A_z * B_e =
        (discGaussZ σ_c M_c ^ 2 * discGaussZ σ_h M_h ^ (2 * d) *
          Real.exp ((1 - ε) * ((d : ℝ) + 1))) ^ n := by
      dsimp only [A_z, B_e]
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← Real.exp_nat_mul]
      congr 1; ring
    linarith
  let φ : (Fin (2 * n) → Ω) → (Fin (2 * n) → ZMod p) × (Fin d → Fin (2 * n) → ZMod p) :=
    fun x =>
      (fun i => (((x i).1.1 - (∑ j : Fin d, ((x i).2 j).1) / 2 : ℤ) : ZMod p),
       fun j i => ((((x i).2 j).1 : ℤ) : ZMod p))
  have hφ_inj : Function.Injective φ := by
    intro x₁ x₂ heq
    have h1 : ∀ i, (((x₁ i).1.1 - (∑ j : Fin d, ((x₁ i).2 j).1) / 2 : ℤ) : ZMod p) =
        (((x₂ i).1.1 - (∑ j : Fin d, ((x₂ i).2 j).1) / 2 : ℤ) : ZMod p) := fun i =>
      congr_fun (congr_arg Prod.fst heq) i
    have h2 : ∀ j i, ((((x₁ i).2 j).1 : ℤ) : ZMod p) = ((((x₂ i).2 j).1 : ℤ) : ZMod p) :=
      fun j i => congr_fun (congr_fun (congr_arg Prod.snd heq) j) i
    funext i
    have hh_eq : (x₁ i).2 = (x₂ i).2 := by
      funext j
      apply Subtype.ext
      have hm1 := Finset.mem_Icc.mp ((x₁ i).2 j).2
      have hm2 := Finset.mem_Icc.mp ((x₂ i).2 j).2
      have hna1 : ((x₁ i).2 j).1.natAbs ≤ M_h := by omega
      have hna2 : ((x₂ i).2 j).1.natAbs ≤ M_h := by omega
      have hle_d : M_h ≤ d * M_h := Nat.le_mul_of_pos_left M_h hd
      exact zmod_intCast_inj_of_two_mul_natAbs_lt _ _ (by omega) (by omega) (h2 j i)
    have hy_eq : (x₁ i).1 = (x₂ i).1 := by
      apply Subtype.ext
      have hna_sum : ∀ x : Fin (2 * n) → Ω,
          ((x i).1.1 - (∑ j : Fin d, ((x i).2 j).1) / 2).natAbs ≤ M_c + d * M_h := by
        intro x
        have hm := Finset.mem_Icc.mp (x i).1.2
        have hmy : (x i).1.1.natAbs ≤ M_c := by omega
        have hsum_na : (∑ j : Fin d, ((x i).2 j).1).natAbs ≤ d * M_h := by
          calc (∑ j : Fin d, ((x i).2 j).1).natAbs
              ≤ ∑ j : Fin d, ((x i).2 j).1.natAbs := Int.natAbs_sum_le _ _
            _ ≤ ∑ _j : Fin d, M_h := Finset.sum_le_sum fun j _ => by
                have hmj := Finset.mem_Icc.mp ((x i).2 j).2; omega
            _ = d * M_h := by simp
        have hdiv_na : ((∑ j : Fin d, ((x i).2 j).1) / 2).natAbs ≤ d * M_h := by omega
        have hsub_na := Int.natAbs_sub_le (x i).1.1 ((∑ j : Fin d, ((x i).2 j).1) / 2)
        omega
      have hx_eq := zmod_intCast_inj_of_two_mul_natAbs_lt _ _
        (lt_of_le_of_lt (Nat.mul_le_mul_left 2 (hna_sum x₁)) hnonwrap)
        (lt_of_le_of_lt (Nat.mul_le_mul_left 2 (hna_sum x₂)) hnonwrap) (h1 i)
      rw [hh_eq] at hx_eq
      omega
    exact Prod.ext hy_eq hh_eq
  have hφ_maps : E.image φ ⊆ Finset.univ.filter good := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    refine mem_filter.mpr ⟨Finset.mem_univ _, fun S => ?_⟩
    have hball_x := (mem_filter.mp hx).2.1 S
    have hcoord_eq : ∀ i : Fin (2 * n),
        ((φ x).1 + ∑ j ∈ S, (φ x).2 j) i =
          (((x i).1.1 - (∑ j : Fin d, ((x i).2 j).1) / 2 + ∑ j ∈ S, ((x i).2 j).1 : ℤ) : ZMod p) := by
      intro i
      rw [Pi.add_apply, Finset.sum_apply]
      dsimp only [φ]
      push_cast
      rfl
    dsimp only [ball]
    calc ∑ i : Fin (2 * n),
          ((min (((φ x).1 + ∑ j ∈ S, (φ x).2 j) i).val
            (p - (((φ x).1 + ∑ j ∈ S, (φ x).2 j) i).val) : ℕ) : ℝ) ^ 2
        ≤ ∑ i : Fin (2 * n), (coordVS S (x i)) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [hcoord_eq i]
          exact centered_residue_sq_le _
      _ ≤ 2 * (n : ℝ) * ((p : ℝ) * ρ / (2 * Real.pi * Real.exp 1)) := hball_x
      _ = 2 * (n : ℝ) * (p : ℝ) * ρ / (2 * Real.pi * Real.exp 1) := by ring
  have hcard_le : (E.card : ℝ) ≤ (((Finset.univ.filter good).card : ℕ) : ℝ) := by
    have hnat : E.card ≤ (Finset.univ.filter good).card := by
      rw [← Finset.card_image_of_injective E hφ_inj]
      exact card_le_card hφ_maps
    exact_mod_cast hnat
  exact le_trans hE_card_ge hcard_le

private lemma base_volume_ge {d M_c M_h : ℕ} {p_r ρ' η ε γ q₁ σ_c σ_h : ℝ}
    (hp_pos : 0 < p_r) (hρ'0 : 0 < ρ') (hη0 : 0 < η) (hη4 : η < 1 / 4) (hγη : γ ≤ η / 2)
    (hσc_pos : 0 < σ_c) (hσh_pos : 0 < σ_h)
    (hσc_sq : σ_c ^ 2 = p_r * ρ' / (2 * Real.pi * Real.exp 1) / ((d : ℝ) + 1))
    (hσh_sq : σ_h ^ 2 = 4 * (p_r * ρ' / (2 * Real.pi * Real.exp 1)) / ((d : ℝ) + 1))
    (hZc_lb : (1 - γ / 4) * Real.sqrt (2 * Real.pi) * σ_c ≤ discGaussZ σ_c M_c)
    (hZh_lb : (1 - γ / 4) * Real.sqrt (2 * Real.pi) * σ_h ≤ discGaussZ σ_h M_h)
    (hq1_le : q₁ ≤ (ρ') ^ (d + 1) * (1 - η) ^ (2 * (d + 1)) * Real.exp (-(ε * ((d : ℝ) + 1))) *
      ((4 : ℝ) ^ d / ((d : ℝ) + 1) ^ (d + 1))) :
    p_r ^ (d + 1) * q₁ ≤
      discGaussZ σ_c M_c ^ 2 * discGaussZ σ_h M_h ^ (2 * d) *
        Real.exp ((1 - ε) * ((d : ℝ) + 1)) := by
  have h1η : 0 ≤ 1 - η := by linarith
  have hZc_eta : (1 - η) * Real.sqrt (2 * Real.pi) * σ_c ≤ discGaussZ σ_c M_c := by
    have : 1 - η ≤ 1 - γ / 4 := by linarith
    have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ Real.sqrt (2 * Real.pi) * σ_c)
    linarith
  have hZh_eta : (1 - η) * Real.sqrt (2 * Real.pi) * σ_h ≤ discGaussZ σ_h M_h := by
    have : 1 - η ≤ 1 - γ / 4 := by linarith
    have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ Real.sqrt (2 * Real.pi) * σ_h)
    linarith
  have hZc2 : (1 - η) ^ 2 * (2 * Real.pi * σ_c ^ 2) ≤ discGaussZ σ_c M_c ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hZc_eta 2
    have h2 : ((1 - η) * Real.sqrt (2 * Real.pi) * σ_c) ^ 2 =
        (1 - η) ^ 2 * (2 * Real.pi * σ_c ^ 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    linarith
  have hZh2 : ((1 - η) ^ 2 * (2 * Real.pi * σ_h ^ 2)) ^ d ≤ discGaussZ σ_h M_h ^ (2 * d) := by
    have h1 := pow_le_pow_left₀ (by positivity) hZh_eta 2
    have h2 : ((1 - η) * Real.sqrt (2 * Real.pi) * σ_h) ^ 2 =
        (1 - η) ^ 2 * (2 * Real.pi * σ_h ^ 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [h2] at h1
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) h1 d
  have hprod_Z :
      ((1 - η) ^ 2 * (2 * Real.pi * σ_c ^ 2)) * ((1 - η) ^ 2 * (2 * Real.pi * σ_h ^ 2)) ^ d *
        Real.exp ((1 - ε) * ((d : ℝ) + 1)) ≤
      discGaussZ σ_c M_c ^ 2 * discGaussZ σ_h M_h ^ (2 * d) *
        Real.exp ((1 - ε) * ((d : ℝ) + 1)) := by
    gcongr
  have hexact :
      ((1 - η) ^ 2 * (2 * Real.pi * σ_c ^ 2)) * ((1 - η) ^ 2 * (2 * Real.pi * σ_h ^ 2)) ^ d *
        Real.exp ((1 - ε) * ((d : ℝ) + 1)) =
      p_r ^ (d + 1) *
        ((ρ') ^ (d + 1) * (1 - η) ^ (2 * (d + 1)) * Real.exp (-(ε * ((d : ℝ) + 1))) *
          ((4 : ℝ) ^ d / ((d : ℝ) + 1) ^ (d + 1))) := by
    have hd1_ne : (d : ℝ) + 1 ≠ 0 := by positivity
    have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have h2pic : 2 * Real.pi * σ_c ^ 2 = p_r * ρ' / (Real.exp 1 * ((d : ℝ) + 1)) := by
      rw [hσc_sq]; field_simp [hpi_ne, he_ne, hd1_ne]
    have h2pih : 2 * Real.pi * σ_h ^ 2 = 4 * p_r * ρ' / (Real.exp 1 * ((d : ℝ) + 1)) := by
      rw [hσh_sq]; field_simp [hpi_ne, he_ne, hd1_ne]
    have hexp_split : Real.exp ((1 - ε) * ((d : ℝ) + 1)) =
        Real.exp 1 ^ (d + 1) * Real.exp (-(ε * ((d : ℝ) + 1))) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      rw [Nat.cast_add, Nat.cast_one]
      ring
    have hpow_eta : (1 - η) ^ (2 * (d + 1)) = (1 - η) ^ 2 * ((1 - η) ^ 2) ^ d := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    have hpow_4 : (4 * p_r * ρ' / (Real.exp 1 * ((d : ℝ) + 1))) ^ d =
        (4 : ℝ) ^ d * p_r ^ d * (ρ') ^ d / (Real.exp 1 ^ d * ((d : ℝ) + 1) ^ d) := by
      rw [div_pow, mul_pow, mul_pow, mul_pow]
    rw [h2pic, h2pih, hexp_split, hpow_eta, mul_pow, hpow_4,
      pow_succ p_r d, pow_succ ρ' d, pow_succ (Real.exp 1) d, pow_succ ((d : ℝ) + 1) d]
    field_simp [he_ne, hd1_ne]
  have hq1_mul :
      p_r ^ (d + 1) * q₁ ≤
        p_r ^ (d + 1) *
          ((ρ') ^ (d + 1) * (1 - η) ^ (2 * (d + 1)) * Real.exp (-(ε * ((d : ℝ) + 1))) *
            ((4 : ℝ) ^ d / ((d : ℝ) + 1) ^ (d + 1))) :=
    mul_le_mul_of_nonneg_left hq1_le (by positivity)
  linarith

private lemma ball_count_for_prime {d : ℕ} (hd : 3 ≤ d)
    {q ρ ρ' η ε γ q₁ : ℝ}
    (hq0 : 0 < q) (_hρ0 : 0 < ρ) (hρ'0 : 0 < ρ') (hρ'lt : ρ' < ρ)
    (_hη0 : 0 < η) (_hη4 : η < 1 / 4) (hε0 : 0 < ε) (_hε4 : ε < 1 / 4)
    (hγ0 : 0 < γ) (hγ4 : γ < 1 / 4) (hγη : γ ≤ η / 2) (hγε : γ ≤ ε / 4)
    (hγδ : γ ≤ (ρ - ρ') / (4 * ρ'))
    (hq_lt_q1 : q < q₁)
    (hq1_le : q₁ ≤ (ρ') ^ (d + 1) * (1 - η) ^ (2 * (d + 1)) * Real.exp (-(ε * ((d : ℝ) + 1))) *
      ((4 : ℝ) ^ d / ((d : ℝ) + 1) ^ (d + 1)))
    {p : ℕ} [Fact p.Prime]
    (hσc_ge : max 1 (80 * max 2 (384 / γ) / γ) ≤
      Real.sqrt ((p : ℝ) * ρ' / (2 * Real.pi * Real.exp 1 * ((d : ℝ) + 1))))
    (hnonwrap :
      2 * (Nat.ceil (max 2 (384 / γ) *
          Real.sqrt ((p : ℝ) * ρ' / (2 * Real.pi * Real.exp 1 * ((d : ℝ) + 1)))) +
        d * Nat.ceil (max 2 (384 / γ) *
          (2 * Real.sqrt ((p : ℝ) * ρ' / (2 * Real.pi * Real.exp 1 * ((d : ℝ) + 1)))))) < p)
    (hround :
      (d : ℝ) / 2 * Real.sqrt ((1 + γ) *
          (2 * Real.sqrt ((p : ℝ) * ρ' / (2 * Real.pi * Real.exp 1 * ((d : ℝ) + 1)))) ^ 2) +
        1 / 4 ≤ (p : ℝ) * (ρ - ρ') / (8 * Real.pi * Real.exp 1)) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      let W := Fin (2 * n) → ZMod p
      let ball := fun w : W => (∑ i, ((min (w i).val (p - (w i).val) : ℕ) : ℝ) ^ 2) ≤
        2 * (n : ℝ) * p * ρ / (2 * Real.pi * Real.exp 1)
      let good := fun z : W × (Fin d → W) => ∀ S : Finset (Fin d), ball (z.1 + ∑ i ∈ S, z.2 i)
      (p : ℝ) ^ ((d + 1) * n) * q ^ n ≤ (((Finset.univ.filter good).card : ℕ) : ℝ) := by
  classical
  let L : ℝ := max 2 (384 / γ)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  let V : ℝ := (p : ℝ) * ρ' / (2 * Real.pi * Real.exp 1)
  have hV_pos : 0 < V := by dsimp only [V]; positivity
  let σ_c : ℝ := Real.sqrt (V / ((d : ℝ) + 1))
  let σ_h : ℝ := 2 * σ_c
  have hσc_eq : σ_c = Real.sqrt ((p : ℝ) * ρ' / (2 * Real.pi * Real.exp 1 * ((d : ℝ) + 1))) := by
    dsimp only [σ_c, V]
    congr 1
    exact div_div _ _ _
  have hσc_ge' : max 1 (80 * L / γ) ≤ σ_c := by rwa [hσc_eq]
  have hσc_pos : 0 < σ_c := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hσc_ge')
  have hσh_ge' : max 1 (80 * L / γ) ≤ σ_h := by
    dsimp only [σ_h]
    have hpos : 0 ≤ max 1 (80 * L / γ) := le_trans zero_le_one (le_max_left _ _)
    linarith
  have hσh_pos : 0 < σ_h := by dsimp only [σ_h]; linarith
  have hσc_sq : σ_c ^ 2 = V / ((d : ℝ) + 1) := Real.sq_sqrt (by positivity)
  have hσh_sq : σ_h ^ 2 = 4 * V / ((d : ℝ) + 1) := by
    dsimp only [σ_h]; rw [mul_pow, hσc_sq]; ring
  let M_c : ℕ := Nat.ceil (L * σ_c)
  let M_h : ℕ := Nat.ceil (L * σ_h)
  have hnonwrap' : 2 * (M_c + d * M_h) < p := by
    dsimp only [M_c, M_h, L, σ_h]
    rwa [hσc_eq]
  obtain ⟨hZc_pos, hZc_lb, hEc_ub, hEc_lb⟩ := discGauss_moments hγ0 hγ4 hσc_ge'
  obtain ⟨hZh_pos, hZh_lb, hEh_ub, hEh_lb⟩ := discGauss_moments hγ0 hγ4 hσh_ge'
  obtain ⟨_, _, hvS_exp, ha_exp⟩ :=
    single_coord_expectations (d := d) (M_c := M_c) (M_h := M_h) hσc_pos hσh_pos
  let δ : ℝ := ρ - ρ'
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  let gap_ball : ℝ := (p : ℝ) * δ / (4 * Real.pi * Real.exp 1)
  have hgap_ball_pos : 0 < gap_ball := by dsimp only [gap_ball]; positivity
  let R_ball : ℝ := (p : ℝ) * ρ / (2 * Real.pi * Real.exp 1)
  have hvS_exp_le : ∀ S : Finset (Fin d),
      ∑ ω : CoordSpace d M_c M_h, coordWeight σ_c σ_h ω * (coordVS S ω) ^ 2 ≤ R_ball - gap_ball := by
    intro S
    have h1 := hvS_exp S
    have hsum_σ : σ_c ^ 2 + (d : ℝ) / 4 * σ_h ^ 2 = V := by
      rw [hσc_sq, hσh_sq]
      field_simp [show (d : ℝ) + 1 ≠ 0 by positivity]
      ring
    have hγV : γ * V ≤ (p : ℝ) * δ / (8 * Real.pi * Real.exp 1) := by
      dsimp only [V, δ]
      have hmul := mul_le_mul_of_nonneg_right hγδ
        (by positivity : 0 ≤ (p : ℝ) * ρ' / (2 * Real.pi * Real.exp 1))
      have heq : (ρ - ρ') / (4 * ρ') * ((p : ℝ) * ρ' / (2 * Real.pi * Real.exp 1)) =
          (p : ℝ) * (ρ - ρ') / (8 * Real.pi * Real.exp 1) := by
        field_simp [hρ'0.ne']; ring
      linarith
    have hsqrt_le : Real.sqrt (discGaussS2 σ_h M_h / discGaussZ σ_h M_h) ≤
        Real.sqrt ((1 + γ) * σ_h ^ 2) := Real.sqrt_le_sqrt hEh_ub
    have hround' : (d : ℝ) / 2 * Real.sqrt ((1 + γ) * σ_h ^ 2) + 1 / 4 ≤
        (p : ℝ) * δ / (8 * Real.pi * Real.exp 1) := by
      dsimp only [δ, σ_h]; rwa [hσc_eq]
    have hpart1 : discGaussS2 σ_c M_c / discGaussZ σ_c M_c +
        (d : ℝ) / 4 * (discGaussS2 σ_h M_h / discGaussZ σ_h M_h) ≤ (1 + γ) * V := by
      rw [← hsum_σ]
      have : (d : ℝ) / 4 * (discGaussS2 σ_h M_h / discGaussZ σ_h M_h) ≤
          (d : ℝ) / 4 * ((1 + γ) * σ_h ^ 2) :=
        mul_le_mul_of_nonneg_left hEh_ub (by positivity)
      linarith
    have hpart2 : (d : ℝ) / 2 * Real.sqrt (discGaussS2 σ_h M_h / discGaussZ σ_h M_h) + 1 / 4 ≤
        (p : ℝ) * δ / (8 * Real.pi * Real.exp 1) := by
      have : (d : ℝ) / 2 * Real.sqrt (discGaussS2 σ_h M_h / discGaussZ σ_h M_h) ≤
          (d : ℝ) / 2 * Real.sqrt ((1 + γ) * σ_h ^ 2) :=
        mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      linarith
    have htarget : V + (p : ℝ) * δ / (8 * Real.pi * Real.exp 1) +
        (p : ℝ) * δ / (8 * Real.pi * Real.exp 1) = R_ball - gap_ball := by
      dsimp only [V, δ, R_ball, gap_ball]; ring
    linarith
  let gap_a : ℝ := ε * ((d : ℝ) + 1) / 4
  have hgap_a_pos : 0 < gap_a := by dsimp only [gap_a]; positivity
  let A_thr : ℝ := (1 - ε) * ((d : ℝ) + 1) / 2
  have ha_exp_ge :
      A_thr + gap_a ≤ ∑ ω : CoordSpace d M_c M_h, coordWeight σ_c σ_h ω * coordAFun σ_c σ_h ω := by
    rw [ha_exp]
    have h1 : (1 - γ) / 2 ≤ (discGaussS2 σ_c M_c / discGaussZ σ_c M_c) / (2 * σ_c ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h2 : (d : ℝ) * (1 - γ) / 2 ≤
        (d : ℝ) * (discGaussS2 σ_h M_h / discGaussZ σ_h M_h) / (2 * σ_h ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hEh_lb (by positivity : (0 : ℝ) ≤ (d : ℝ))
      linarith
    have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have h3 : A_thr + gap_a ≤ (1 - γ) * ((d : ℝ) + 1) / 2 := by
      dsimp only [A_thr, gap_a]
      nlinarith
    linarith
  obtain ⟨N_cheb, hN_cheb⟩ := good_event_prob_ge_half (d := d) (M_c := M_c) (M_h := M_h)
    hσc_pos hσh_pos hgap_ball_pos hgap_a_pos hvS_exp_le ha_exp_ge
  have hbase_ge :
      (p : ℝ) ^ (d + 1) * q₁ ≤
        discGaussZ σ_c M_c ^ 2 * discGaussZ σ_h M_h ^ (2 * d) *
          Real.exp ((1 - ε) * ((d : ℝ) + 1)) :=
    base_volume_ge hp_pos hρ'0 _hη0 _hη4 hγη hσc_pos hσh_pos hσc_sq hσh_sq hZc_lb hZh_lb hq1_le
  let N3 : ℕ := Nat.ceil (q / (q₁ - q)) + 1
  refine ⟨max N_cheb N3, fun n hn => ?_⟩
  have hprob := hN_cheb n (le_trans (le_max_left _ _) hn)
  have hcount := count_good_cubes_from_E (d := d) (M_c := M_c) (M_h := M_h) (p := p) (n := n)
    (by omega : 1 ≤ d) hnonwrap' hZc_pos hZh_pos hprob
  have hq1_pos : 0 < q₁ := lt_trans hq0 hq_lt_q1
  have hpow_n := pow_le_pow_left₀ (by positivity) hbase_ge n
  rw [mul_pow, ← pow_mul] at hpow_n
  have hhalf_q : q ^ n ≤ (1 / 2) * q₁ ^ n := by
    have hbern : 2 ≤ (q₁ / q) ^ n := by
      have h1 : 1 + (n : ℝ) * (q₁ / q - 1) ≤ (1 + (q₁ / q - 1)) ^ n :=
        one_add_mul_le_pow (by
          have : 1 < q₁ / q := (one_lt_div hq0).mpr hq_lt_q1
          linarith) n
      have hq_diff_pos : 0 < q₁ - q := by linarith
      have hn3 : N3 ≤ n := le_trans (le_max_right _ _) hn
      have hn_ge_N3 : q / (q₁ - q) ≤ (n : ℝ) := by
        have hc := Nat.le_ceil (q / (q₁ - q))
        have h2 : ((Nat.ceil (q / (q₁ - q)) : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn3
        linarith
      have hmul : 1 ≤ (n : ℝ) * (q₁ / q - 1) := by
        have heq : q₁ / q - 1 = (q₁ - q) / q := by field_simp [hq0.ne']
        rw [heq]
        have h := mul_le_mul_of_nonneg_right hn_ge_N3 (by positivity : 0 ≤ (q₁ - q) / q)
        have hcan : q / (q₁ - q) * ((q₁ - q) / q) = 1 := by
          field_simp [hq0.ne', hq_diff_pos.ne']
        linarith
      have hadd : 1 + (q₁ / q - 1) = q₁ / q := by ring
      rw [hadd] at h1
      linarith
    rw [div_pow, le_div_iff₀ (pow_pos hq0 n)] at hbern
    linarith
  have h1 : (p : ℝ) ^ ((d + 1) * n) * q ^ n ≤ (1 / 2) * ((p : ℝ) ^ ((d + 1) * n) * q₁ ^ n) := by
    calc (p : ℝ) ^ ((d + 1) * n) * q ^ n
        ≤ (p : ℝ) ^ ((d + 1) * n) * ((1 / 2) * q₁ ^ n) :=
          mul_le_mul_of_nonneg_left hhalf_q (by positivity)
      _ = (1 / 2) * ((p : ℝ) ^ ((d + 1) * n) * q₁ ^ n) := by ring
  calc (p : ℝ) ^ ((d + 1) * n) * q ^ n
      ≤ (1 / 2) * ((p : ℝ) ^ ((d + 1) * n) * q₁ ^ n) := h1
    _ ≤ (1 / 2) * (discGaussZ σ_c M_c ^ 2 * discGaussZ σ_h M_h ^ (2 * d) *
          Real.exp ((1 - ε) * ((d : ℝ) + 1))) ^ n :=
        mul_le_mul_of_nonneg_left hpow_n (by norm_num)
    _ ≤ _ := hcount

private lemma exists_p0_for_ball {d : ℕ} (hd : 3 ≤ d)
    {ρ ρ' γ : ℝ} (hρ'0 : 0 < ρ') (hρ'lt : ρ' < ρ) (hγ0 : 0 < γ) :
    ∃ p₀ : ℕ, ∀ p : ℕ, p₀ ≤ p →
      max 1 (80 * max 2 (384 / γ) / γ) ≤
        Real.sqrt ((p : ℝ) * ρ' / (2 * Real.pi * Real.exp 1 * ((d : ℝ) + 1))) ∧
      2 * (Nat.ceil (max 2 (384 / γ) *
            Real.sqrt ((p : ℝ) * ρ' / (2 * Real.pi * Real.exp 1 * ((d : ℝ) + 1)))) +
          d * Nat.ceil (max 2 (384 / γ) *
            (2 * Real.sqrt ((p : ℝ) * ρ' / (2 * Real.pi * Real.exp 1 * ((d : ℝ) + 1)))))) < p ∧
      (d : ℝ) / 2 * Real.sqrt ((1 + γ) *
            (2 * Real.sqrt ((p : ℝ) * ρ' / (2 * Real.pi * Real.exp 1 * ((d : ℝ) + 1)))) ^ 2) +
          1 / 4 ≤ (p : ℝ) * (ρ - ρ') / (8 * Real.pi * Real.exp 1) := by
  let L : ℝ := max 2 (384 / γ)
  have hL2 : 2 ≤ L := le_max_left _ _
  have hL_pos : 0 < L := by linarith
  let c₀ : ℝ := ρ' / (2 * Real.pi * Real.exp 1 * ((d : ℝ) + 1))
  have hc0_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  let S_min : ℝ := max 1 (80 * L / γ)
  have hSmin_pos : 0 < S_min := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let K_nw : ℝ := 2 * (1 + 2 * (d : ℝ)) * L * Real.sqrt c₀ + 2 * (1 + (d : ℝ))
  have hKnw_pos : 0 < K_nw := by dsimp only [K_nw]; positivity
  let δ : ℝ := ρ - ρ'
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  let c_rd : ℝ := δ / (8 * Real.pi * Real.exp 1)
  have hcrd_pos : 0 < c_rd := by dsimp only [c_rd]; positivity
  let K_rd : ℝ := (d : ℝ) * Real.sqrt ((1 + γ) * c₀) + 1 / 4
  have hKrd_pos : 0 < K_rd := by dsimp only [K_rd]; positivity
  let P1 : ℕ := Nat.ceil (S_min ^ 2 / c₀) + 1
  let P2 : ℕ := Nat.ceil ((K_nw + 1) ^ 2) + 1
  let P3 : ℕ := Nat.ceil ((K_rd / c_rd) ^ 2) + 1
  refine ⟨max P1 (max P2 P3), fun p hp => ?_⟩
  have hp1 : P1 ≤ p := le_trans (le_max_left _ _) hp
  have hp2 : P2 ≤ p := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hp
  have hp3 : P3 ≤ p := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hp
  have hp_1 : (1 : ℝ) ≤ (p : ℝ) := by
    have : 1 ≤ p := le_trans (Nat.le_add_left 1 _) hp1
    exact_mod_cast this
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hsqp_ge1 : 1 ≤ Real.sqrt (p : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hp_1
  have harg : (p : ℝ) * ρ' / (2 * Real.pi * Real.exp 1 * ((d : ℝ) + 1)) = (p : ℝ) * c₀ := by
    dsimp only [c₀]; ring
  have hsq_eq : Real.sqrt ((p : ℝ) * ρ' / (2 * Real.pi * Real.exp 1 * ((d : ℝ) + 1))) =
      Real.sqrt (p : ℝ) * Real.sqrt c₀ := by
    rw [harg, Real.sqrt_mul hp_pos.le]
  refine ⟨?_, ?_, ?_⟩
  · -- Condition 1: S_min ≤ σ_c
    rw [harg]
    change S_min ≤ Real.sqrt ((p : ℝ) * c₀)
    have hp_ge : S_min ^ 2 / c₀ ≤ (p : ℝ) := by
      have hc := Nat.le_ceil (S_min ^ 2 / c₀)
      have h2 : ((Nat.ceil (S_min ^ 2 / c₀) : ℕ) : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hp1
      linarith
    have hmul : S_min ^ 2 ≤ (p : ℝ) * c₀ := (div_le_iff₀ hc0_pos).mp hp_ge
    rw [← Real.sqrt_sq hSmin_pos.le]
    exact Real.sqrt_le_sqrt hmul
  · -- Condition 2: non-wrapping
    have hp_ge : (K_nw + 1) ^ 2 ≤ (p : ℝ) := by
      have hc := Nat.le_ceil ((K_nw + 1) ^ 2)
      have h2 : ((Nat.ceil ((K_nw + 1) ^ 2) : ℕ) : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hp2
      linarith
    have hsqp_ge : K_nw + 1 ≤ Real.sqrt (p : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ K_nw + 1)]
      exact Real.sqrt_le_sqrt hp_ge
    have hreal : (2 * (Nat.ceil (L * Real.sqrt ((p : ℝ) * ρ' / (2 * Real.pi * Real.exp 1 * ((d : ℝ) + 1)))) +
        d * Nat.ceil (L * (2 * Real.sqrt ((p : ℝ) * ρ' / (2 * Real.pi * Real.exp 1 * ((d : ℝ) + 1)))))) : ℝ) <
        (p : ℝ) := by
      rw [hsq_eq]
      have hc1 : (Nat.ceil (L * (Real.sqrt (p : ℝ) * Real.sqrt c₀)) : ℝ) <
          L * (Real.sqrt (p : ℝ) * Real.sqrt c₀) + 1 := Nat.ceil_lt_add_one (by positivity)
      have hc2 : (Nat.ceil (L * (2 * (Real.sqrt (p : ℝ) * Real.sqrt c₀))) : ℝ) <
          L * (2 * (Real.sqrt (p : ℝ) * Real.sqrt c₀)) + 1 := Nat.ceil_lt_add_one (by positivity)
      have hbound : 2 * ((Nat.ceil (L * (Real.sqrt (p : ℝ) * Real.sqrt c₀)) : ℝ) +
          (d : ℝ) * (Nat.ceil (L * (2 * (Real.sqrt (p : ℝ) * Real.sqrt c₀))) : ℝ)) <
          K_nw * Real.sqrt (p : ℝ) := by
        dsimp only [K_nw]
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
        have hstep1 : 2 * ((Nat.ceil (L * (Real.sqrt (p : ℝ) * Real.sqrt c₀)) : ℝ) +
            (d : ℝ) * (Nat.ceil (L * (2 * (Real.sqrt (p : ℝ) * Real.sqrt c₀))) : ℝ)) <
            2 * ((L * (Real.sqrt (p : ℝ) * Real.sqrt c₀) + 1) +
              (d : ℝ) * (L * (2 * (Real.sqrt (p : ℝ) * Real.sqrt c₀)) + 1)) := by
          nlinarith
        have hstep2 : 2 * ((L * (Real.sqrt (p : ℝ) * Real.sqrt c₀) + 1) +
            (d : ℝ) * (L * (2 * (Real.sqrt (p : ℝ) * Real.sqrt c₀)) + 1)) ≤
            (2 * (1 + 2 * (d : ℝ)) * L * Real.sqrt c₀ + 2 * (1 + (d : ℝ))) * Real.sqrt (p : ℝ) := by
          nlinarith
        linarith
      have hsq2 : K_nw * Real.sqrt (p : ℝ) ≤ (p : ℝ) := by
        have : K_nw * Real.sqrt (p : ℝ) ≤ Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
        rwa [Real.mul_self_sqrt hp_pos.le] at this
      linarith
    exact_mod_cast hreal
  · -- Condition 3: rounding error bound
    have hp_ge : (K_rd / c_rd) ^ 2 ≤ (p : ℝ) := by
      have hc := Nat.le_ceil ((K_rd / c_rd) ^ 2)
      have h2 : ((Nat.ceil ((K_rd / c_rd) ^ 2) : ℕ) : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hp3
      linarith
    have hsqp_ge : K_rd / c_rd ≤ Real.sqrt (p : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ K_rd / c_rd)]
      exact Real.sqrt_le_sqrt hp_ge
    rw [hsq_eq]
    have hlhs_eq :
        (d : ℝ) / 2 * Real.sqrt ((1 + γ) * (2 * (Real.sqrt (p : ℝ) * Real.sqrt c₀)) ^ 2) + 1 / 4 =
        (d : ℝ) * Real.sqrt ((1 + γ) * c₀) * Real.sqrt (p : ℝ) + 1 / 4 := by
      have hinner : (1 + γ) * (2 * (Real.sqrt (p : ℝ) * Real.sqrt c₀)) ^ 2 =
          4 * ((1 + γ) * c₀) * (p : ℝ) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hp_pos.le, Real.sq_sqrt hc0_pos.le]
        ring
      rw [hinner, Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]]
      ring
    rw [hlhs_eq]
    have h1 : (d : ℝ) * Real.sqrt ((1 + γ) * c₀) * Real.sqrt (p : ℝ) + 1 / 4 ≤
        K_rd * Real.sqrt (p : ℝ) := by
      dsimp only [K_rd]; nlinarith
    have h2 : K_rd * Real.sqrt (p : ℝ) ≤ c_rd * (p : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hsqp_ge hcrd_pos.le
      have hcancel : c_rd * (K_rd / c_rd) = K_rd := by field_simp [hcrd_pos.ne']
      have h3 : K_rd ≤ c_rd * Real.sqrt (p : ℝ) := by linarith
      have h4 := mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg (p : ℝ))
      have h5 : c_rd * Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = c_rd * (p : ℝ) := by
        rw [mul_assoc, Real.mul_self_sqrt hp_pos.le]
      linarith
    have hrhs : c_rd * (p : ℝ) = (p : ℝ) * (ρ - ρ') / (8 * Real.pi * Real.exp 1) := by
      dsimp only [c_rd, δ]; ring
    linarith

end

end BenGreenU4BallAux

theorem Conjectures.BenGreen.U4Ball : (by
  classical
  exact
    ∀ d : ℕ, 3 ≤ d → ∀ q : ℝ, 0 < q → q < (4 : ℝ)^d / ((d : ℝ)+1)^(d+1) →
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    let W := Fin (2*n) → ZMod p
    let ball := fun w : W => (∑ i, ((min (w i).val (p - (w i).val) : ℕ) : ℝ)^2) ≤
      2 * (n : ℝ) * p * ρ / (2 * Real.pi * Real.exp 1)
    let good := fun z : W × (Fin d → W) => ∀ S : Finset (Fin d), ball (z.1 + ∑ i ∈ S, z.2 i)
    (p : ℝ)^((d+1)*n) * q^n ≤ (((Finset.univ.filter good).card : ℕ) : ℝ)) := by
  classical
  intro d hd q hq0 hq_lt
  obtain ⟨ρ, ρ', η, ε, γ, q₁, hρ0, hρ1, hρ'0, hρ'lt, hη0, hη4, hε0, hε4,
    hγ0, hγ4, hγη, hγε, hγδ, hq_lt_q1, hq1_le⟩ :=
    BenGreenU4BallAux.exists_ball_params hd hq0 hq_lt
  obtain ⟨p₀, hp₀⟩ := BenGreenU4BallAux.exists_p0_for_ball hd hρ'0 hρ'lt hγ0
  refine ⟨ρ, hρ0, hρ1, p₀, fun p _ hp => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hp₀ p hp
  exact BenGreenU4BallAux.ball_count_for_prime hd hq0 hρ0 hρ'0 hρ'lt hη0 hη4 hε0 hε4
    hγ0 hγ4 hγη hγε hγδ hq_lt_q1 hq1_le h1 h2 h3
