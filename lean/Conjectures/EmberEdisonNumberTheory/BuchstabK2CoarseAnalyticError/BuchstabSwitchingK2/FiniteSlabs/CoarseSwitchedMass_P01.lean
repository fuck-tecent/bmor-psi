import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.CoarseSwitchedRem

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.CoarseSwitchedMass (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
The upstream snapshot records no licence; the SPDX line is to be added before submission.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators Classical

open Complex MeasureTheory Set

private lemma sum_union_le_add {ι : Type*} [DecidableEq ι] (A B : Finset ι) (f : ι → ℝ)
    (hf : ∀ x ∈ A ∩ B, 0 ≤ f x) :
    ∑ x ∈ A ∪ B, f x ≤ (∑ x ∈ A, f x) + (∑ x ∈ B, f x) := by
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
  have hi : 0 ≤ ∑ x ∈ A ∩ B, f x := Finset.sum_nonneg hf
  linarith

private lemma pMomFloor10_nonneg (r : ℕ) : 0 ≤ pMomFloor10 r := by
  unfold pMomFloor10; dsimp only
  split_ifs with h
  · exact le_rfl
  · simp only [bltInt_eq, decide_eq_true_eq] at h; omega

private lemma pMomCeil10_nonneg (u : ℕ) (hu : 0 < u) : 0 ≤ pMomCeil10 u := by
  unfold pMomCeil10; dsimp only
  have hden : (0 : ℤ) < 40 * (u : ℤ) * (u : ℤ) * (u : ℤ) := by positivity
  have hnum : (0 : ℤ) ≤ (20 * (u : ℤ) * (u : ℤ) + 10 * (u : ℤ) + 13) * SCALE := by
    have := SCALE_pos; positivity
  have hcd := ceilDiv_nonneg_local hnum hden
  omega

theorem checkGridMass4Range_sound
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {primes : List ℕ} (hprimes : checkOddPrimes2980 primes = true)
    {g : CoarsePrimeGrid} (hg : checkSingleCoarseGrid primes g = true)
    {j4 : ℕ} (hj4 : 2 ≤ j4) (hj4_le : 4 * j4 ≤ g.maxBin) (hj4_60 : 4 * j4 * g.step ≤ 60000) :
    0 ≤ g.mass4Tab.get j4 ∧
    (∑ p ∈ binPrimes ((j4 - 1) * (4 * g.step)) (j4 * (4 * g.step)), (1 : ℝ) / (p : ℝ)) ≤
      (g.mass4Tab.get j4 : ℝ) / (SCALE : ℝ) := by
  have hg' := hg
  unfold checkSingleCoarseGrid at hg'
  simp only [Bool.and_eq_true] at hg'
  have hm4 := hg'.2
  have hj4_lt : j4 < 1 + g.maxBin / 4 := by omega
  obtain ⟨b1, b2, b3, b4, hb1, hb2, hb3, hb4, hsum⟩ :=
    checkGridMass4Range_get (g.maxBin / 4) 1 hm4 j4 (by omega) hj4_lt
  have hstep_pos : 0 < g.step := by
    have hst := hg'.1.1.1.1
    simp only [Bool.or_eq_true, beq_iff_eq] at hst; omega
  have h1 := checkSingleCoarseGrid_bin_sound hGRH hprimes hg (by omega : 1 ≤ 4 * j4 - 3) (by omega)
    (le_trans (Nat.mul_le_mul_right g.step (by omega)) hj4_60) hb1
  have h2 := checkSingleCoarseGrid_bin_sound hGRH hprimes hg (by omega : 1 ≤ 4 * j4 - 2) (by omega)
    (le_trans (Nat.mul_le_mul_right g.step (by omega)) hj4_60) hb2
  have h3 := checkSingleCoarseGrid_bin_sound hGRH hprimes hg (by omega : 1 ≤ 4 * j4 - 1) (by omega)
    (le_trans (Nat.mul_le_mul_right g.step (by omega)) hj4_60) hb3
  have h4 := checkSingleCoarseGrid_bin_sound hGRH hprimes hg (by omega : 1 ≤ 4 * j4) hj4_le hj4_60 hb4
  simp only [beq_false_of_ne (by omega : 4 * j4 - 3 ≠ 1),
    beq_false_of_ne (by omega : 4 * j4 - 2 ≠ 1),
    beq_false_of_ne (by omega : 4 * j4 - 1 ≠ 1),
    beq_false_of_ne (by omega : 4 * j4 ≠ 1), Bool.false_eq_true, ↓reduceIte] at h1 h2 h3 h4
  have hm1 := h1.2.2.2.2.2.2.1.2
  have hm2 := h2.2.2.2.2.2.2.1.2
  have hm3 := h3.2.2.2.2.2.2.1.2
  have hm4b := h4.2.2.2.2.2.2.1.2
  have hsplit : binPrimes ((j4 - 1) * (4 * g.step)) (j4 * (4 * g.step)) =
      binPrimes ((4 * j4 - 3 - 1) * g.step) ((4 * j4 - 3) * g.step) ∪
      binPrimes ((4 * j4 - 2 - 1) * g.step) ((4 * j4 - 2) * g.step) ∪
      binPrimes ((4 * j4 - 1 - 1) * g.step) ((4 * j4 - 1) * g.step) ∪
      binPrimes ((4 * j4 - 1) * g.step) ((4 * j4) * g.step) := by
    have he0 : (j4 - 1) * (4 * g.step) = (4 * j4 - 3 - 1) * g.step := by
      have : (j4 - 1) * 4 = 4 * j4 - 3 - 1 := by omega
      rw [← Nat.mul_assoc, this]
    have he1 : 4 * j4 - 2 - 1 = 4 * j4 - 3 := by omega
    have he2 : 4 * j4 - 1 - 1 = 4 * j4 - 2 := by omega
    have he4 : j4 * (4 * g.step) = (4 * j4) * g.step := by ring
    rw [he0, he1, he2, he4]
    have hle1 : Nat.floor (Real.exp (((4 * j4 - 3 - 1) * g.step : ℕ) : ℝ)) ≤
        Nat.floor (Real.exp (((4 * j4 - 3) * g.step : ℕ) : ℝ)) :=
      Nat.floor_mono (Real.exp_le_exp.mpr (by exact_mod_cast Nat.mul_le_mul_right g.step (by omega)))
    have hle2 : Nat.floor (Real.exp (((4 * j4 - 3) * g.step : ℕ) : ℝ)) ≤
        Nat.floor (Real.exp (((4 * j4 - 2) * g.step : ℕ) : ℝ)) :=
      Nat.floor_mono (Real.exp_le_exp.mpr (by exact_mod_cast Nat.mul_le_mul_right g.step (by omega)))
    have hle3 : Nat.floor (Real.exp (((4 * j4 - 2) * g.step : ℕ) : ℝ)) ≤
        Nat.floor (Real.exp (((4 * j4 - 1) * g.step : ℕ) : ℝ)) :=
      Nat.floor_mono (Real.exp_le_exp.mpr (by exact_mod_cast Nat.mul_le_mul_right g.step (by omega)))
    have hle4 : Nat.floor (Real.exp (((4 * j4 - 1) * g.step : ℕ) : ℝ)) ≤
        Nat.floor (Real.exp (((4 * j4) * g.step : ℕ) : ℝ)) :=
      Nat.floor_mono (Real.exp_le_exp.mpr (by exact_mod_cast Nat.mul_le_mul_right g.step (by omega)))
    ext p; simp only [binPrimes, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
    by_cases hpr : p.Prime ∧ 3 ≤ p
    · simp only [hpr, and_true]; omega
    · simp only [hpr, and_false, or_self]
  have hsum_le :
      (∑ p ∈ binPrimes ((j4 - 1) * (4 * g.step)) (j4 * (4 * g.step)), (1 : ℝ) / (p : ℝ)) ≤
      (∑ p ∈ binPrimes ((4 * j4 - 3 - 1) * g.step) ((4 * j4 - 3) * g.step), (1 : ℝ) / (p : ℝ)) +
      (∑ p ∈ binPrimes ((4 * j4 - 2 - 1) * g.step) ((4 * j4 - 2) * g.step), (1 : ℝ) / (p : ℝ)) +
      (∑ p ∈ binPrimes ((4 * j4 - 1 - 1) * g.step) ((4 * j4 - 1) * g.step), (1 : ℝ) / (p : ℝ)) +
      (∑ p ∈ binPrimes ((4 * j4 - 1) * g.step) ((4 * j4) * g.step), (1 : ℝ) / (p : ℝ)) := by
    rw [hsplit]
    have hunion : ∀ A B : Finset ℕ, ∑ p ∈ A ∪ B, (1 : ℝ) / (p : ℝ) ≤
        (∑ p ∈ A, (1 : ℝ) / (p : ℝ)) + (∑ p ∈ B, (1 : ℝ) / (p : ℝ)) := fun A B =>
      sum_union_le_add A B _ (fun _ _ => by positivity)
    exact (hunion _ _).trans (add_le_add ((hunion _ _).trans (add_le_add (hunion _ _) le_rfl)) le_rfl)
  have hbd : (∑ p ∈ binPrimes ((j4 - 1) * (4 * g.step)) (j4 * (4 * g.step)), (1 : ℝ) / (p : ℝ)) ≤
      (g.mass4Tab.get j4 : ℝ) / (SCALE : ℝ) := by
    rw [hsum]
    have hcast : ((b1.massHi + b2.massHi + b3.massHi + b4.massHi : ℤ) : ℝ) / (SCALE : ℝ) =
        (b1.massHi : ℝ) / (SCALE : ℝ) + (b2.massHi : ℝ) / (SCALE : ℝ) +
        (b3.massHi : ℝ) / (SCALE : ℝ) + (b4.massHi : ℝ) / (SCALE : ℝ) := by push_cast; ring
    rw [hcast]; linarith only [hsum_le, hm1, hm2, hm3, hm4b]
  exact ⟨nonneg_of_div_scale_nonneg ((Finset.sum_nonneg fun _ _ => by positivity).trans hbd), hbd⟩

private lemma exp_two_thousandths_le : Real.exp (2 / 1000 : ℝ) ≤ 100200201 / 100000000 := by
  have hb := Real.exp_bound (x := (2 / 1000 : ℝ)) (n := 4)
    (by rw [abs_of_nonneg (by norm_num)]; norm_num) (by decide)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero] at hb
  have h1 := (abs_sub_le_iff.mp hb).1
  norm_num [Nat.factorial] at h1
  linarith only [h1]

private lemma hasDerivAt_linearTailPrim {U₀ Δ : ℝ} (hU : 0 < U₀) (hΔ : 0 < Δ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt
      (fun s => (s ^ 2 / (2 * U₀)) * (1 + 1 / (2 * Δ) - Real.log (s / U₀) / Δ))
      ((x / U₀) * (1 - Real.log (x / U₀) / Δ)) x := by
  have h1 : HasDerivAt (fun s => s ^ 2 / (2 * U₀)) (x / U₀) x := by
    have h := (hasDerivAt_pow 2 x).div_const (2 * U₀)
    convert h using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; field_simp [hU.ne']
  have hlog : HasDerivAt (fun s => Real.log (s / U₀)) (x⁻¹) x := by
    have hq : HasDerivAt (fun s => s / U₀) (1 / U₀) x := (hasDerivAt_id x).div_const U₀
    have h := hq.log (div_pos hx hU).ne'
    convert h using 1; field_simp [hx.ne', hU.ne']
  have h2 : HasDerivAt (fun s => 1 + 1 / (2 * Δ) - Real.log (s / U₀) / Δ) (-(x⁻¹ / Δ)) x := by
    have h := (hasDerivAt_const x (1 + 1 / (2 * Δ))).sub (hlog.div_const Δ)
    convert h using 1; ring
  have hprod : HasDerivAt
      (fun s => (s ^ 2 / (2 * U₀)) * (1 + 1 / (2 * Δ) - Real.log (s / U₀) / Δ))
      ((x / U₀) * (1 + 1 / (2 * Δ) - Real.log (x / U₀) / Δ) + (x ^ 2 / (2 * U₀)) * (-(x⁻¹ / Δ))) x :=
    h1.mul h2
  convert hprod using 1
  field_simp [hU.ne', hΔ.ne', hx.ne']; ring

theorem sum_logSmoothLinear_tail_le
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {U₀ : ℝ} (hU_pos : 0 < U₀) (hlog60 : 60 ≤ Real.log U₀) :
    let Δ : ℝ := 1 / 1000
    (∑ s ∈ (Finset.Ioc (Nat.floor U₀) (Nat.floor (U₀ * Real.exp Δ))).filter Nat.Prime,
        (logSmoothLinearKernelC Δ ((s : ℝ) / U₀)).re) ≤
      U₀ * ((6 / 10000 : ℝ) / Real.log U₀) := by
  intro Δ
  have hΔ_pos : (0 : ℝ) < Δ := by dsimp [Δ]; norm_num
  have hU_ge60 : Real.exp 60 ≤ U₀ := (Real.le_log_iff_exp_le hU_pos).mp hlog60
  have hU_ge20 : (20 : ℝ) ^ 20 ≤ U₀ :=
    (twenty_pow_le_exp_three_mul 20).trans (by
      have h60 : ((3 * 20 : ℕ) : ℝ) = 60 := by norm_num
      rw [h60]; exact hU_ge60)
  set M₀ := Nat.floor U₀
  set M₁ := Nat.floor (U₀ * Real.exp Δ)
  have hM1_le : (M₁ : ℝ) ≤ U₀ * Real.exp Δ := Nat.floor_le (mul_nonneg hU_pos.le (Real.exp_pos _).le)
  have hltM : M₀ < M₁ := by
    have hstep : U₀ + 2 < U₀ * Real.exp Δ := by
      have hexp : 1 + Δ ≤ Real.exp Δ := by linarith [Real.add_one_le_exp Δ]
      have h1 : U₀ * (1 + Δ) ≤ U₀ * Real.exp Δ := mul_le_mul_of_nonneg_left hexp hU_pos.le
      have h2 : (20 : ℝ) ^ 20 * Δ > 2 := by dsimp [Δ]; norm_num
      have h3 : 2 < U₀ * Δ := h2.trans_le (mul_le_mul_of_nonneg_right hU_ge20 hΔ_pos.le)
      linarith
    have hlt' : (M₀ : ℝ) + 1 < (M₁ : ℝ) := by linarith [Nat.lt_floor_add_one (U₀ * Real.exp Δ), Nat.floor_le hU_pos.le]
    have hlt'' : (M₀ : ℝ) < (M₁ : ℝ) := by linarith
    exact_mod_cast hlt''
  let hfun : ℝ → ℝ := fun x => (x / U₀) * (1 - Real.log (x / U₀) / Δ)
  let gfun : ℝ → ℝ := fun x => hfun x / Real.log x
  have hh_nn : ∀ x ∈ Set.Icc U₀ (U₀ * Real.exp Δ), 0 ≤ hfun x := fun x hx => by
    have hx_pos : 0 < x := lt_of_lt_of_le hU_pos hx.1
    have hdiv_le : x / U₀ ≤ Real.exp Δ := (div_le_iff₀ hU_pos).mpr (by linarith [hx.2])
    have hlog_le : Real.log (x / U₀) ≤ Δ := by
      have h1 := Real.log_le_log (div_pos hx_pos hU_pos) hdiv_le
      rwa [Real.log_exp] at h1
    have hsub_nn : 0 ≤ 1 - Real.log (x / U₀) / Δ := sub_nonneg.mpr ((div_le_one hΔ_pos).mpr hlog_le)
    exact mul_nonneg (div_nonneg hx_pos.le hU_pos.le) hsub_nn
  have hh_anti : AntitoneOn hfun (Set.Icc U₀ (U₀ * Real.exp Δ)) := by
    have hderiv_h : ∀ x ∈ Set.Icc U₀ (U₀ * Real.exp Δ),
        HasDerivAt hfun ((1 / U₀) * (1 - Real.log (x / U₀) / Δ - 1 / Δ)) x := fun x hx => by
      have hx_pos : 0 < x := lt_of_lt_of_le hU_pos hx.1
      have h1 : HasDerivAt (fun s => s / U₀) (1 / U₀) x := (hasDerivAt_id x).div_const U₀
      have hlog : HasDerivAt (fun s => Real.log (s / U₀)) x⁻¹ x := by
        have h := h1.log (div_pos hx_pos hU_pos).ne'
        convert h using 1; field_simp [hx_pos.ne', hU_pos.ne']
      have h2 : HasDerivAt (fun s => 1 - Real.log (s / U₀) / Δ) (-(x⁻¹ / Δ)) x := by
        have h := (hasDerivAt_const x (1 : ℝ)).sub (hlog.div_const Δ)
        convert h using 1; ring
      have hp : HasDerivAt hfun ((1 / U₀) * (1 - Real.log (x / U₀) / Δ) + (x / U₀) * (-(x⁻¹ / Δ))) x := h1.mul h2
      convert hp using 1; field_simp [hx_pos.ne', hU_pos.ne', hΔ_pos.ne']; ring
    exact antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x hx => (hderiv_h x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hderiv_h x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hx' := interior_subset hx
        rw [(hderiv_h x hx').deriv]
        have hlog_nn : 0 ≤ Real.log (x / U₀) := Real.log_nonneg ((one_le_div hU_pos).mpr hx'.1)
        have hneg : 1 - Real.log (x / U₀) / Δ - 1 / Δ ≤ 0 := by
          have h1 : 1 ≤ 1 / Δ := by dsimp [Δ]; norm_num
          have h2 : 0 ≤ Real.log (x / U₀) / Δ := div_nonneg hlog_nn hΔ_pos.le
          linarith
        exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg zero_le_one hU_pos.le) hneg)
  have hh_le1 : ∀ x ∈ Set.Icc U₀ (U₀ * Real.exp Δ), hfun x ≤ 1 := fun x hx => by
    have hU_le_exp : U₀ ≤ U₀ * Real.exp Δ := by nlinarith [Real.one_le_exp hΔ_pos.le]
    have hle := hh_anti ⟨le_rfl, hU_le_exp⟩ hx hx.1
    have hU_val : hfun U₀ = 1 := by dsimp [hfun]; rw [div_self hU_pos.ne', Real.log_one]; norm_num
    rwa [hU_val] at hle
  have hg_anti : ∀ {x y : ℝ}, x ∈ Set.Icc U₀ (U₀ * Real.exp Δ) → y ∈ Set.Icc U₀ (U₀ * Real.exp Δ) →
      x ≤ y → gfun y ≤ gfun x := fun {x y} hx hy hxy => by
    dsimp [gfun]
    have hlx : 0 < Real.log x := lt_of_lt_of_le (by linarith) (hlog60.trans (Real.log_le_log hU_pos hx.1))
    have hly : Real.log x ≤ Real.log y := Real.log_le_log (lt_of_lt_of_le hU_pos hx.1) hxy
    exact div_le_div₀ (hh_nn x hx) (hh_anti hx hy hxy) hlx hly
  have hmem_Icc : ∀ n ∈ Finset.Ioc M₀ M₁, (n : ℝ) ∈ Set.Icc U₀ (U₀ * Real.exp Δ) := fun n hn => by
    rcases Finset.mem_Ioc.mp hn with ⟨h1, h2⟩
    refine ⟨(Nat.lt_floor_add_one U₀).le.trans (by exact_mod_cast h1),
      (Nat.cast_le.mpr h2).trans hM1_le⟩
  have hpr_le :
      (∑ s ∈ (Finset.Ioc M₀ M₁).filter Nat.Prime, (logSmoothLinearKernelC Δ ((s : ℝ) / U₀)).re) ≤
      ∑ n ∈ Finset.Ioc M₀ M₁, ArithmeticFunction.vonMangoldt n * gfun (n : ℝ) := by
    have heq : (∑ s ∈ (Finset.Ioc M₀ M₁).filter Nat.Prime, (logSmoothLinearKernelC Δ ((s : ℝ) / U₀)).re) =
        ∑ s ∈ (Finset.Ioc M₀ M₁).filter Nat.Prime, ArithmeticFunction.vonMangoldt s * gfun (s : ℝ) := by
      refine Finset.sum_congr rfl fun s hs => ?_
      have hsI := (Finset.mem_filter.mp hs).1
      have hspr := (Finset.mem_filter.mp hs).2
      have hs_mem := hmem_Icc s hsI
      have hs_gt : U₀ < (s : ℝ) := (Nat.lt_floor_add_one U₀).trans_le (by exact_mod_cast (Finset.mem_Ioc.mp hsI).1)
      have hdiv_gt1 : ¬ ((s : ℝ) / U₀ ≤ 1) := not_le.mpr ((one_lt_div hU_pos).mpr hs_gt)
      have hdiv_le : (s : ℝ) / U₀ ≤ Real.exp Δ := (div_le_iff₀ hU_pos).mpr (by linarith [hs_mem.2])
      have hdiv_pos : 0 < (s : ℝ) / U₀ := div_pos (lt_trans hU_pos hs_gt) hU_pos
      unfold logSmoothLinearKernelC
      simp only [hdiv_pos, hdiv_gt1, hdiv_le, ↓reduceIte, Complex.ofReal_re]
      have hls : Real.log (s : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hspr.one_lt)).ne'
      dsimp [gfun, hfun]
      rw [ArithmeticFunction.vonMangoldt_apply_prime hspr]; field_simp [hls]
    rw [heq]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset Nat.Prime _) fun n hn _ => ?_
    have hn_mem := hmem_Icc n hn
    have hln : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (by linarith) (hlog60.trans (Real.log_le_log hU_pos hn_mem.1))
    exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (div_nonneg (hh_nn _ hn_mem) hln.le)
  let fn : ℕ → ℝ := fun n => gfun (n : ℝ)
  have habel := abel_sum_vonMangoldt_eq hltM fn
  have hPsi := abs_chebyshev_psi_sub_le_schoenfeld_of_grh hGRH
  set B_R : ℝ := (199 / 5000 : ℝ) * Real.sqrt (U₀ * Real.exp Δ) * (Real.log U₀ + Δ) ^ 2
  have hR_bd : ∀ n : ℕ, M₀ ≤ n → n ≤ M₁ → |Chebyshev.psi (n : ℝ) - (n : ℝ)| ≤ B_R := by
    intro n hn0 hn1
    have hM0_e19 : Real.exp 19 ≤ (M₀ : ℝ) := by
      have h1 : Real.exp 19 + 1 ≤ U₀ := by
        have h2 : Real.exp 19 * 2 ≤ Real.exp 60 := by
          rw [show (60 : ℝ) = 19 + 41 by norm_num, Real.exp_add]
          exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (41 : ℝ)]) (Real.exp_pos 19).le
        linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 19)]
      linarith [Nat.lt_floor_add_one U₀]
    have hn_e19 : Real.exp 19 ≤ (n : ℝ) := hM0_e19.trans (by exact_mod_cast hn0)
    have hn_le : (n : ℝ) ≤ U₀ * Real.exp Δ := (Nat.cast_le.mpr hn1).trans hM1_le
    have hln_le : Real.log (n : ℝ) ≤ Real.log U₀ + Δ := by
      have h1 := Real.log_le_log (lt_of_lt_of_le (Real.exp_pos 19) hn_e19) hn_le
      rwa [Real.log_mul hU_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
    have hln_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 19)])
    refine (hPsi (n : ℝ) hn_e19).trans ?_
    dsimp [B_R]; rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (Real.sqrt_le_sqrt hn_le)
      (pow_le_pow_left₀ hln_nn hln_le 2) (sq_nonneg _) (Real.sqrt_nonneg _)) (by norm_num)
  have hfn_nn : ∀ n ∈ Finset.Ioc M₀ M₁, 0 ≤ fn n := fun n hn => by
    have hm := hmem_Icc n hn
    exact div_nonneg (hh_nn _ hm) (lt_of_lt_of_le (by linarith) (hlog60.trans (Real.log_le_log hU_pos hm.1))).le
  have hfn_le_inv : ∀ n ∈ Finset.Ioc M₀ M₁, fn n ≤ 1 / Real.log U₀ := fun n hn => by
    have hm := hmem_Icc n hn
    exact div_le_div₀ zero_le_one (hh_le1 _ hm) (by linarith) (Real.log_le_log hU_pos hm.1)
  have hfn_M1_nn : 0 ≤ fn M₁ := hfn_nn M₁ (Finset.mem_Ioc.mpr ⟨hltM, le_rfl⟩)
  have hfn_M01_le : fn (M₀ + 1) ≤ 1 / Real.log U₀ := hfn_le_inv (M₀ + 1) (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
  have hrem_bd :
      (Chebyshev.psi (M₁ : ℝ) - (M₁ : ℝ)) * fn M₁ -
      (Chebyshev.psi (M₀ : ℝ) - (M₀ : ℝ)) * fn (M₀ + 1) +
      ∑ n ∈ Finset.Ico (M₀ + 1) M₁, (Chebyshev.psi (n : ℝ) - (n : ℝ)) * (fn n - fn (n + 1)) ≤
      2 * B_R * (1 / Real.log U₀) := by
    have h1 : (Chebyshev.psi (M₁ : ℝ) - (M₁ : ℝ)) * fn M₁ ≤ B_R * fn M₁ :=
      mul_le_mul_of_nonneg_right (abs_le.mp (hR_bd M₁ hltM.le le_rfl)).2 hfn_M1_nn
    have h2 : -(Chebyshev.psi (M₀ : ℝ) - (M₀ : ℝ)) * fn (M₀ + 1) ≤ B_R * fn (M₀ + 1) := by
      have hlo := (abs_le.mp (hR_bd M₀ le_rfl hltM.le)).1
      have hnn := hfn_nn (M₀ + 1) (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
      nlinarith
    have h3 : ∑ n ∈ Finset.Ico (M₀ + 1) M₁, (Chebyshev.psi (n : ℝ) - (n : ℝ)) * (fn n - fn (n + 1)) ≤
        B_R * (fn (M₀ + 1) - fn M₁) := by
      have hpt : ∀ n ∈ Finset.Ico (M₀ + 1) M₁,
          (Chebyshev.psi (n : ℝ) - (n : ℝ)) * (fn n - fn (n + 1)) ≤ B_R * (fn n - fn (n + 1)) := fun n hn => by
        rcases Finset.mem_Ico.mp hn with ⟨hn1, hn2⟩
        have hdiff : 0 ≤ fn n - fn (n + 1) := sub_nonneg.mpr (hg_anti
          (hmem_Icc n (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩))
          (hmem_Icc (n + 1) (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)) (by push_cast; linarith))
        exact mul_le_mul_of_nonneg_right (abs_le.mp (hR_bd n (by omega) (by omega))).2 hdiff
      have htel : ∑ n ∈ Finset.Ico (M₀ + 1) M₁, (fn n - fn (n + 1)) = fn (M₀ + 1) - fn M₁ := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show M₀ + 1 ≤ M₁ by omega)
        rw [hd]; clear h1 h2 hpt hd
        induction d with
        | zero => simp
        | succ d' ihd =>
          rw [show M₀ + 1 + (d' + 1) = (M₀ + 1 + d') + 1 by omega, Finset.sum_Ico_succ_top (by omega), ihd]; ring
      exact (Finset.sum_le_sum hpt).trans (by rw [← Finset.mul_sum, htel])
    have hBR_nn : 0 ≤ B_R := by positivity
    have h4 : 2 * B_R * fn (M₀ + 1) ≤ 2 * B_R * (1 / Real.log U₀) :=
      mul_le_mul_of_nonneg_left hfn_M01_le (by positivity)
    linarith only [h1, h2, h3, h4]
  have hmain_bd : ∑ n ∈ Finset.Ioc M₀ M₁, fn n ≤
      (1 / Real.log U₀) * (1 + U₀ * (51 / 100000 : ℝ)) := by
    have hsplit : Finset.Ioc M₀ M₁ = insert (M₀ + 1) (Finset.Ioc (M₀ + 1) M₁) := by
      ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnot : M₀ + 1 ∉ Finset.Ioc (M₀ + 1) M₁ := by simp
    rw [hsplit, Finset.sum_insert hnot]
    let H : ℝ → ℝ := fun s => (s ^ 2 / (2 * U₀)) * (1 + 1 / (2 * Δ) - Real.log (s / U₀) / Δ)
    have hstep_H : ∀ n ∈ Finset.Ioc (M₀ + 1) M₁,
        hfun (n : ℝ) ≤ H (n : ℝ) - H ((n - 1 : ℕ) : ℝ) := fun n hn => by
      rcases Finset.mem_Ioc.mp hn with ⟨hn1, hn2⟩
      have hnm1_mem : ((n - 1 : ℕ) : ℝ) ∈ Set.Icc U₀ (U₀ * Real.exp Δ) :=
        hmem_Icc (n - 1) (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
      have hn_mem : (n : ℝ) ∈ Set.Icc U₀ (U₀ * Real.exp Δ) :=
        hmem_Icc n (Finset.mem_Ioc.mpr ⟨by omega, hn2⟩)
      have hlt_n : ((n - 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : n - 1 < n)
      have hmv := exists_hasDerivAt_eq_slope H hfun hlt_n
        (fun t ht => (hasDerivAt_linearTailPrim hU_pos hΔ_pos (lt_of_lt_of_le hU_pos (hnm1_mem.1.trans ht.1))).continuousAt.continuousWithinAt)
        (fun t ht => hasDerivAt_linearTailPrim hU_pos hΔ_pos (lt_of_lt_of_le hU_pos (hnm1_mem.1.trans ht.1.le)))
      rcases hmv with ⟨c, ⟨hc1, hc2⟩, hslope⟩
      have hden : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
      rw [hden, div_one] at hslope
      have hc_mem : c ∈ Set.Icc U₀ (U₀ * Real.exp Δ) := ⟨hnm1_mem.1.trans hc1.le, hc2.le.trans hn_mem.2⟩
      linarith [hh_anti hc_mem hn_mem hc2.le]
    have hsum_h : ∑ n ∈ Finset.Ioc (M₀ + 1) M₁, hfun (n : ℝ) ≤
        H (M₁ : ℝ) - H ((M₀ + 1 : ℕ) : ℝ) := by
      have h1 := Finset.sum_le_sum hstep_H
      have htel : ∑ n ∈ Finset.Ioc (M₀ + 1) M₁, (H (n : ℝ) - H ((n - 1 : ℕ) : ℝ)) =
          H (M₁ : ℝ) - H ((M₀ + 1 : ℕ) : ℝ) := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show M₀ + 1 ≤ M₁ by omega)
        rw [hd]; clear h1 hstep_H hd
        induction d with
        | zero => simp
        | succ d' ihd =>
          have hI : Finset.Ioc (M₀ + 1) (M₀ + 1 + (d' + 1)) =
              insert (M₀ + 1 + (d' + 1)) (Finset.Ioc (M₀ + 1) (M₀ + 1 + d')) := by
            ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          have hni : M₀ + 1 + (d' + 1) ∉ Finset.Ioc (M₀ + 1) (M₀ + 1 + d') := by simp
          rw [hI, Finset.sum_insert hni, ihd]
          have hsub : M₀ + 1 + (d' + 1) - 1 = M₀ + 1 + d' := by omega
          rw [hsub]; ring
      exact h1.trans htel.le
    have hH_mono : MonotoneOn H (Set.Icc U₀ (U₀ * Real.exp Δ)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun t ht => (hasDerivAt_linearTailPrim hU_pos hΔ_pos (lt_of_lt_of_le hU_pos ht.1)).continuousAt.continuousWithinAt)
        (fun t ht => (hasDerivAt_linearTailPrim hU_pos hΔ_pos (lt_of_lt_of_le hU_pos (interior_subset ht).1)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have ht' := interior_subset ht
          rw [(hasDerivAt_linearTailPrim hU_pos hΔ_pos (lt_of_lt_of_le hU_pos ht'.1)).deriv]
          exact hh_nn t ht')
    have hH_diff : H (M₁ : ℝ) - H ((M₀ + 1 : ℕ) : ℝ) ≤ H (U₀ * Real.exp Δ) - H U₀ := by
      have hM1_in := hmem_Icc M₁ (Finset.mem_Ioc.mpr ⟨hltM, le_rfl⟩)
      have hM01_in := hmem_Icc (M₀ + 1) (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
      have hU_le_exp : U₀ ≤ U₀ * Real.exp Δ := by nlinarith [Real.one_le_exp hΔ_pos.le]
      have htop : H (M₁ : ℝ) ≤ H (U₀ * Real.exp Δ) := hH_mono hM1_in ⟨hU_le_exp, le_rfl⟩ hM1_le
      have hbot : H U₀ ≤ H ((M₀ + 1 : ℕ) : ℝ) := hH_mono ⟨le_rfl, hU_le_exp⟩ hM01_in hM01_in.1
      linarith
    have hH_eval : H (U₀ * Real.exp Δ) - H U₀ ≤ U₀ * (51 / 100000 : ℝ) := by
      dsimp [H]
      rw [mul_div_cancel_left₀ _ hU_pos.ne', Real.log_exp, div_self hΔ_pos.ne',
        div_self hU_pos.ne', Real.log_one]
      have hsq : (U₀ * Real.exp Δ) ^ 2 = U₀ ^ 2 * Real.exp (2 / 1000 : ℝ) := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; dsimp [Δ]; norm_num
      rw [hsq]
      have hrew : (U₀ ^ 2 * Real.exp (2 / 1000 : ℝ)) / (2 * U₀) * (1 + 1 / (2 * Δ) - 1) -
          U₀ ^ 2 / (2 * U₀) * (1 + 1 / (2 * Δ) - 0 / Δ) =
          U₀ * ((Real.exp (2 / 1000 : ℝ) - 1 - 2 * Δ) / (4 * Δ)) := by
        field_simp [hU_pos.ne', hΔ_pos.ne']; ring
      rw [hrew]
      have hnum : (Real.exp (2 / 1000 : ℝ) - 1 - 2 * Δ) / (4 * Δ) ≤ 51 / 100000 := by
        have he := exp_two_thousandths_le
        dsimp [Δ]; rw [div_le_iff₀ (by norm_num)]; linarith only [he]
      exact mul_le_mul_of_nonneg_left hnum hU_pos.le
    have htail_le : ∑ n ∈ Finset.Ioc (M₀ + 1) M₁, fn n ≤
        (1 / Real.log U₀) * ∑ n ∈ Finset.Ioc (M₀ + 1) M₁, hfun (n : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      have hm := hmem_Icc n (Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Ioc.mp hn).1; omega, (Finset.mem_Ioc.mp hn).2⟩)
      dsimp [fn, gfun]
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_left (hh_nn _ hm) (by linarith) (Real.log_le_log hU_pos hm.1)
    have htot := htail_le.trans (mul_le_mul_of_nonneg_left (hsum_h.trans (hH_diff.trans hH_eval)) (by positivity))
    linarith only [hfn_M01_le, htot]
  have herr_le : 1 + 2 * B_R ≤ U₀ * (9 / 100000 : ℝ) := by
    have h1_le : (1 : ℝ) ≤ U₀ * (1 / 100000 : ℝ) := by
      have : (1 : ℝ) ≤ (20 : ℝ) ^ 20 * (1 / 100000 : ℝ) := by norm_num
      exact this.trans (mul_le_mul_of_nonneg_right hU_ge20 (by norm_num))
    have hBR_le : 2 * B_R ≤ U₀ * (8 / 100000 : ℝ) := by
      have hsq_exp : Real.sqrt (U₀ * Real.exp Δ) ≤ Real.sqrt U₀ * 2 := by
        rw [Real.sqrt_mul hU_pos.le]
        have h2 : Real.sqrt (Real.exp Δ) ≤ 2 := by
          calc Real.sqrt (Real.exp Δ) ≤ Real.sqrt (Real.exp (2 / 1000 : ℝ)) :=
                Real.sqrt_le_sqrt (Real.exp_le_exp.mpr (by dsimp [Δ]; norm_num))
            _ ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (exp_two_thousandths_le.trans (by norm_num))
            _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        exact mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
      have hlog_sq_div : (Real.log U₀ + Δ) ^ 2 / Real.sqrt U₀ ≤ 1 / 10000 := by
        set y := Real.log U₀ / 2
        have hy30 : (30 : ℝ) ≤ y := by dsimp [y]; linarith
        have hstep1 : Real.log U₀ + Δ ≤ 2 * (y + 2) := by dsimp [y, Δ]; linarith
        have hsq_id : (Real.sqrt U₀)⁻¹ = (Real.exp (-y / 2)) ^ 2 := by
          rw [← Real.exp_nat_mul, show (2 : ℕ) * (-y / 2) = -(Real.log U₀ / 2) by dsimp [y]; ring,
            Real.exp_neg, Real.exp_half, Real.exp_log hU_pos]
        have hlin : (y + 2) * Real.exp (-y / 2) ≤ 62 / (20 : ℝ) ^ 10 * Real.exp 15 := by
          have h60 := linear_exp_neg_half_le_of_ge_60 (u := y + 30) (by linarith)
          have hle1 : (y + 2) * Real.exp (-y / 2) ≤ (y + 30 + 2) * Real.exp (-y / 2) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
          have heq : Real.exp (-y / 2) = Real.exp (-(y + 30) / 2) * Real.exp 15 := by
            rw [← Real.exp_add]; congr 1; ring
          calc (y + 2) * Real.exp (-y / 2)
              ≤ (y + 30 + 2) * Real.exp (-y / 2) := hle1
            _ = ((y + 30 + 2) * Real.exp (-(y + 30) / 2)) * Real.exp 15 := by rw [heq]; ring
            _ ≤ (62 / (20 : ℝ) ^ 10) * Real.exp 15 := mul_le_mul_of_nonneg_right h60 (Real.exp_pos _).le
        have he15 : Real.exp 15 ≤ (3 : ℝ) ^ 15 := by
          have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
          calc Real.exp 15 = (Real.exp 1) ^ 15 := by rw [← Real.exp_nat_mul]; norm_num
            _ ≤ 3 ^ 15 := pow_le_pow_left₀ (Real.exp_pos _).le he3 15
        have hlin_num : (y + 2) * Real.exp (-y / 2) ≤ 1 / 1000 := by
          have h1 : (62 / (20 : ℝ) ^ 10) * (3 : ℝ) ^ 15 ≤ 1 / 1000 := by norm_num
          exact hlin.trans ((mul_le_mul_of_nonneg_left he15 (by positivity)).trans h1)
        rw [div_eq_mul_inv, hsq_id]
        calc (Real.log U₀ + Δ) ^ 2 * (Real.exp (-y / 2)) ^ 2
            ≤ (2 * (y + 2)) ^ 2 * (Real.exp (-y / 2)) ^ 2 :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by dsimp [Δ]; linarith) hstep1 2) (sq_nonneg _)
          _ = 4 * ((y + 2) * Real.exp (-y / 2)) ^ 2 := by ring
          _ ≤ 4 * (1 / 1000 : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (by linarith) (Real.exp_pos _).le) hlin_num 2) (by norm_num)
          _ ≤ 1 / 10000 := by norm_num
      have hsq_pos : 0 < Real.sqrt U₀ := Real.sqrt_pos.mpr hU_pos
      have hU_eq : U₀ = Real.sqrt U₀ * Real.sqrt U₀ := (Real.mul_self_sqrt hU_pos.le).symm
      dsimp [B_R]
      calc 2 * ((199 / 5000 : ℝ) * Real.sqrt (U₀ * Real.exp Δ) * (Real.log U₀ + Δ) ^ 2)
          ≤ 2 * ((199 / 5000 : ℝ) * (Real.sqrt U₀ * 2) * (Real.log U₀ + Δ) ^ 2) := by gcongr
        _ = (199 / 1250 : ℝ) * U₀ * ((Real.log U₀ + Δ) ^ 2 / Real.sqrt U₀) := by
            have h1 : (199 / 1250 : ℝ) * U₀ * ((Real.log U₀ + Δ) ^ 2 / Real.sqrt U₀) =
                (199 / 1250 : ℝ) * (Real.sqrt U₀ * Real.sqrt U₀) * ((Real.log U₀ + Δ) ^ 2 / Real.sqrt U₀) := by rw [← hU_eq]
            rw [h1]; field_simp [hsq_pos.ne']; ring
        _ ≤ (199 / 1250 : ℝ) * U₀ * (1 / 10000 : ℝ) :=
            mul_le_mul_of_nonneg_left hlog_sq_div (by positivity)
        _ ≤ U₀ * (8 / 100000 : ℝ) := by linarith
    linarith only [h1_le, hBR_le]
  have hcomb : ∑ n ∈ Finset.Ioc M₀ M₁, ArithmeticFunction.vonMangoldt n * fn n ≤
      (1 / Real.log U₀) * (U₀ * (6 / 10000 : ℝ)) := by
    have hinv_nn : 0 ≤ 1 / Real.log U₀ := by positivity
    have htot1 : ∑ n ∈ Finset.Ioc M₀ M₁, ArithmeticFunction.vonMangoldt n * fn n ≤
        (1 / Real.log U₀) * (1 + U₀ * (51 / 100000 : ℝ)) + 2 * B_R * (1 / Real.log U₀) := by
      linarith only [habel, hmain_bd, hrem_bd]
    have htot2 : (1 / Real.log U₀) * (1 + U₀ * (51 / 100000 : ℝ)) + 2 * B_R * (1 / Real.log U₀) =
        (1 / Real.log U₀) * (1 + 2 * B_R + U₀ * (51 / 100000 : ℝ)) := by ring
    rw [htot2] at htot1
    refine htot1.trans (mul_le_mul_of_nonneg_left ?_ hinv_nn)
    linarith only [herr_le]
  have hfin : (1 / Real.log U₀) * (U₀ * (6 / 10000 : ℝ)) = U₀ * ((6 / 10000 : ℝ) / Real.log U₀) := by ring
  exact hpr_le.trans (hcomb.trans_eq hfin)

theorem sum_inv_primes_narrow_le
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {u : ℝ} (hu300 : 300 ≤ u) :
    let Δ : ℝ := 1 / 1000
    (∑ p ∈ (Finset.Ioc (Nat.floor (Real.exp u)) (Nat.floor (Real.exp (u + Δ)))).filter Nat.Prime,
        (1 : ℝ) / (p : ℝ)) ≤ 2 * Δ / u := by
  intro Δ
  have hΔ_pos : (0 : ℝ) < Δ := by dsimp [Δ]; norm_num
  have hu_pos : (0 : ℝ) < u := by linarith
  set U := Real.exp u
  set M₀ := Nat.floor U
  set M₁ := Nat.floor (Real.exp (u + Δ))
  have hU_pos : 0 < U := Real.exp_pos u
  have hU_ge : (20 : ℝ) ^ 20 ≤ U :=
    (twenty_pow_le_exp_three_mul 20).trans (Real.exp_le_exp.mpr (by norm_num; linarith))
  have hM0_le : (M₀ : ℝ) ≤ U := Nat.floor_le hU_pos.le
  have hM1_le : (M₁ : ℝ) ≤ U * Real.exp Δ := by
    rw [← Real.exp_add]; exact Nat.floor_le (Real.exp_pos _).le
  have hM0_le_M1 : M₀ ≤ M₁ := Nat.floor_mono (Real.exp_le_exp.mpr (by linarith))
  have hpr_le :
      (∑ p ∈ (Finset.Ioc M₀ M₁).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
      (1 / (u * U)) * (Chebyshev.psi (M₁ : ℝ) - Chebyshev.psi (M₀ : ℝ)) := by
    have hpsi_diff : Chebyshev.psi (M₁ : ℝ) - Chebyshev.psi (M₀ : ℝ) =
        ∑ n ∈ Finset.Ioc M₀ M₁, ArithmeticFunction.vonMangoldt n := by
      rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast, Nat.floor_natCast]
      have hsplit : Finset.Icc 0 M₁ = Finset.Icc 0 M₀ ∪ Finset.Ioc M₀ M₁ := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
      have hdisj : Disjoint (Finset.Icc 0 M₀) (Finset.Ioc M₀ M₁) := by
        rw [Finset.disjoint_left]; intro n h1 h2
        simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj]; ring
    rw [hpsi_diff, Finset.mul_sum]
    refine (Finset.sum_le_sum fun p hp => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset Nat.Prime _) fun _ _ _ =>
        mul_nonneg (by positivity) ArithmeticFunction.vonMangoldt_nonneg)
    have hpI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
    have hpr := (Finset.mem_filter.mp hp).2
    have hp_gt : U < (p : ℝ) := (Nat.lt_floor_add_one U).trans_le (by exact_mod_cast hpI.1)
    have hlogp : u < Real.log (p : ℝ) := (Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr hpr.pos)).mpr hp_gt
    rw [ArithmeticFunction.vonMangoldt_apply_prime hpr, one_div_mul_eq_div, div_le_div_iff₀ (Nat.cast_pos.mpr hpr.pos) (mul_pos hu_pos hU_pos)]
    calc (1 : ℝ) * (u * U) = u * U := one_mul _
      _ ≤ Real.log (p : ℝ) * (p : ℝ) := mul_le_mul hlogp.le hp_gt.le hU_pos.le (by linarith)
      _ = Real.log (p : ℝ) * (p : ℝ) := rfl

  have hPsi := abs_chebyshev_psi_sub_le_schoenfeld_of_grh hGRH
  have hM0_e19 : Real.exp 19 ≤ (M₀ : ℝ) := by
    have h2 : Real.exp 19 * 2 ≤ U := by
      have : Real.exp 19 * 2 ≤ Real.exp 60 := by
        rw [show (60 : ℝ) = 19 + 41 by norm_num, Real.exp_add]
        exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (41 : ℝ)]) (Real.exp_pos 19).le
      exact this.trans (Real.exp_le_exp.mpr (by linarith))
    linarith [Nat.lt_floor_add_one U, Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 19)]
  have hM1_e19 : Real.exp 19 ≤ (M₁ : ℝ) := hM0_e19.trans (by exact_mod_cast hM0_le_M1)
  have hlogM1 : Real.log (M₁ : ℝ) ≤ u + Δ := by
    have h1 := Real.log_le_log (lt_of_lt_of_le (Real.exp_pos 19) hM1_e19) hM1_le
    rwa [Real.log_mul hU_pos.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at h1
  have hlogM0 : Real.log (M₀ : ℝ) ≤ u + Δ := by
    have h1 := Real.log_le_log (lt_of_lt_of_le (Real.exp_pos 19) hM0_e19) hM0_le
    rw [Real.log_exp] at h1; linarith
  set B : ℝ := (199 / 5000 : ℝ) * Real.sqrt (U * Real.exp Δ) * (u + Δ) ^ 2
  have hR0 : |Chebyshev.psi (M₀ : ℝ) - (M₀ : ℝ)| ≤ B := by
    refine (hPsi (M₀ : ℝ) hM0_e19).trans ?_
    dsimp [B]; rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (Real.sqrt_le_sqrt (hM0_le.trans (by nlinarith [Real.one_le_exp hΔ_pos.le])))
      (pow_le_pow_left₀ (Real.log_nonneg (by linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 19)])) hlogM0 2)
      (sq_nonneg _) (Real.sqrt_nonneg _)) (by norm_num)
  have hR1 : |Chebyshev.psi (M₁ : ℝ) - (M₁ : ℝ)| ≤ B := by
    refine (hPsi (M₁ : ℝ) hM1_e19).trans ?_
    dsimp [B]; rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (Real.sqrt_le_sqrt hM1_le)
      (pow_le_pow_left₀ (Real.log_nonneg (by linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 19)])) hlogM1 2)
      (sq_nonneg _) (Real.sqrt_nonneg _)) (by norm_num)
  have hdiff_M : (M₁ : ℝ) - (M₀ : ℝ) ≤ U * (Real.exp Δ - 1) + 1 := by
    linarith [Nat.lt_floor_add_one U, hM1_le]
  have hexpΔ : Real.exp Δ - 1 ≤ 11 / 10 * Δ := by
    have he2 := exp_two_thousandths_le
    have h1 : Real.exp Δ ≤ Real.exp (2 / 1000 : ℝ) := Real.exp_le_exp.mpr (by dsimp [Δ]; norm_num)

    have hb := Real.exp_bound (x := Δ) (n := 2) (by dsimp [Δ]; rw [abs_of_nonneg (by norm_num)]; norm_num) (by decide)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at hb
    have h2 := (abs_sub_le_iff.mp hb).1
    dsimp [Δ] at h2 ⊢; norm_num [Nat.factorial] at h2; linarith only [h2]
  have hB_le : 1 + 2 * B ≤ U * (9 / 10 * Δ) := by
    have h1_le : (1 : ℝ) ≤ U * (1 / 10 * Δ) := by
      have : (1 : ℝ) ≤ (20 : ℝ) ^ 20 * (1 / 10 * Δ) := by dsimp [Δ]; norm_num
      exact this.trans (mul_le_mul_of_nonneg_right hU_ge (by positivity))
    have hsq_exp : Real.sqrt (U * Real.exp Δ) ≤ Real.sqrt U * 2 := by
      rw [Real.sqrt_mul hU_pos.le]
      have h2 : Real.sqrt (Real.exp Δ) ≤ 2 := by
        calc Real.sqrt (Real.exp Δ) ≤ Real.sqrt (Real.exp (2 / 1000 : ℝ)) :=
              Real.sqrt_le_sqrt (Real.exp_le_exp.mpr (by dsimp [Δ]; norm_num))
          _ ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (exp_two_thousandths_le.trans (by norm_num))
          _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      exact mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
    have hlog_div : (u + Δ) ^ 2 / Real.sqrt U ≤ 1 / 10000 := by
      set y := u / 2
      have hy60 : (60 : ℝ) ≤ y := by dsimp [y]; linarith
      have hlin := linear_exp_neg_half_le_of_ge_60 hy60
      have hsq_id : (Real.sqrt U)⁻¹ = (Real.exp (-y / 2)) ^ 2 := by
        rw [← Real.exp_nat_mul, show (2 : ℕ) * (-y / 2) = -(u / 2) by dsimp [y]; ring,
          Real.exp_neg, Real.exp_half]
      have hstep1 : u + Δ ≤ 2 * (y + 2) := by dsimp [y, Δ]; linarith
      rw [div_eq_mul_inv, hsq_id]
      calc (u + Δ) ^ 2 * (Real.exp (-y / 2)) ^ 2
          ≤ (2 * (y + 2)) ^ 2 * (Real.exp (-y / 2)) ^ 2 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hstep1 2) (sq_nonneg _)
        _ = 4 * ((y + 2) * Real.exp (-y / 2)) ^ 2 := by ring
        _ ≤ 4 * (62 / (20 : ℝ) ^ 10) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlin 2) (by norm_num)
        _ ≤ 1 / 10000 := by norm_num
    have h2B : 2 * B ≤ U * (8 / 10 * Δ) := by
      have hsq_pos : 0 < Real.sqrt U := Real.sqrt_pos.mpr hU_pos
      have hU_eq : U = Real.sqrt U * Real.sqrt U := (Real.mul_self_sqrt hU_pos.le).symm
      dsimp [B]
      calc 2 * ((199 / 5000 : ℝ) * Real.sqrt (U * Real.exp Δ) * (u + Δ) ^ 2)
          ≤ 2 * ((199 / 5000 : ℝ) * (Real.sqrt U * 2) * (u + Δ) ^ 2) := by gcongr
        _ = (199 / 1250 : ℝ) * U * ((u + Δ) ^ 2 / Real.sqrt U) := by
            field_simp [hsq_pos.ne']; rw [Real.sq_sqrt hU_pos.le]; ring
        _ ≤ (199 / 1250 : ℝ) * U * (1 / 10000 : ℝ) := mul_le_mul_of_nonneg_left hlog_div (by positivity)
        _ ≤ U * (8 / 10 * Δ) := by dsimp [Δ]; linarith
    linarith only [h1_le, h2B]
  have hpsi_bd : Chebyshev.psi (M₁ : ℝ) - Chebyshev.psi (M₀ : ℝ) ≤ U * (2 * Δ) := by
    have h1 := (abs_le.mp hR1).2
    have h0 := (abs_le.mp hR0).1
    have hmul := mul_le_mul_of_nonneg_left hexpΔ hU_pos.le
    calc Chebyshev.psi (M₁ : ℝ) - Chebyshev.psi (M₀ : ℝ)
        = (Chebyshev.psi (M₁ : ℝ) - (M₁ : ℝ)) - (Chebyshev.psi (M₀ : ℝ) - (M₀ : ℝ)) + ((M₁ : ℝ) - (M₀ : ℝ)) := by ring
      _ ≤ B - (-B) + (U * (Real.exp Δ - 1) + 1) := by linarith only [h1, h0, hdiff_M]
      _ = U * (Real.exp Δ - 1) + (1 + 2 * B) := by ring
      _ ≤ U * (11 / 10 * Δ) + U * (9 / 10 * Δ) := add_le_add hmul hB_le
      _ = U * (2 * Δ) := by ring
  calc _ ≤ (1 / (u * U)) * (U * (2 * Δ)) :=
        hpr_le.trans (mul_le_mul_of_nonneg_left hpsi_bd (by positivity))
    _ = 2 * Δ / u := by field_simp [hu_pos.ne', hU_pos.ne']

theorem sum_logSmoothLinear_Ioc_le
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {gs : CoarseSharedGrids} (hGrids : checkCoarseSharedGrids gs = true)
    {a b qLow rLow sumJK q r N : ℕ}
    (hrLow300 : 300 ≤ rLow) (hqLow_lt : qLow + 2 * rLow < b)
    (ha_le_b : a ≤ b) (hN_pos : 0 < N)
    (hlogN_lo : (a : ℝ) ≤ Real.log (N : ℝ)) (hlogN_hi : Real.log (N : ℝ) ≤ (b : ℝ))
    (hq_gt : Real.exp (qLow : ℝ) < (q : ℝ)) (hr_gt : Real.exp (rLow : ℝ) < (r : ℝ))
    (hqr_hi : Real.log (q : ℝ) + Real.log (r : ℝ) ≤ (sumJK : ℝ)) :
    let Δ : ℝ := 1 / 1000
    let U₀ : ℝ := (N : ℝ) / ((q : ℝ) * (r : ℝ))
    let uLow := if Nat.ble a (sumJK + rLow) then rLow else a - sumJK
    let uHigh := b - qLow - rLow
    let kept := pMomCeil10 uLow
    let diffUR := uHigh - rLow
    let remF := if Nat.ble diffUR 12 then (pMomFloor10 rLow * getListIntD gs.expNegEven13 diffUR) / SCALE else 0
    bltInt remF kept = true ∧
    (∑ s ∈ (Finset.Ioc r (Nat.floor (U₀ * Real.exp Δ))).filter Nat.Prime,
        (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re) ≤
      U₀ * (((kept - remF : ℤ) : ℝ) / (SCALE : ℝ)) * Real.exp (2 * Δ) := by
  intro Δ U₀ uLow uHigh kept diffUR remF
  have hS := SCALE_real_pos
  have hS_posZ : (0 : ℤ) < SCALE := SCALE_pos
  have hΔ_pos : (0 : ℝ) < Δ := by dsimp [Δ]; norm_num
  have hq_pos : (0 : ℝ) < (q : ℝ) := lt_trans (Real.exp_pos _) hq_gt
  have hr_pos : (0 : ℝ) < (r : ℝ) := lt_trans (Real.exp_pos _) hr_gt
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hU₀_pos : 0 < U₀ := div_pos hNR (mul_pos hq_pos hr_pos)
  have huLow_ge : rLow ≤ uLow := by
    dsimp [uLow]
    by_cases h : Nat.ble a (sumJK + rLow) = true
    · simp only [h, ↓reduceIte]; exact le_rfl
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      have : ¬ (a ≤ sumJK + rLow) := fun hm => h (Nat.ble_eq.mpr hm); omega
  have huLow_ge300 : 300 ≤ uLow := hrLow300.trans huLow_ge
  have hdiffUR_ge1 : 1 ≤ diffUR := by dsimp [diffUR, uHigh]; omega
  have hGrids' := hGrids
  unfold checkCoarseSharedGrids at hGrids'
  simp only [Bool.and_eq_true, beq_iff_eq] at hGrids'
  have hexp13_eq : gs.expNegEven13 = (List.range 14).map (fun d => (expNegI (2 * d) 1).lo) := hGrids'.1.2
  have hkept_ge : 1 / (2 * (uLow : ℝ)) ≤ (kept : ℝ) / (SCALE : ℝ) := by
    dsimp [kept]; unfold pMomCeil10; dsimp only
    have hu_pos : (0 : ℝ) < (uLow : ℝ) := by exact_mod_cast (by omega : 0 < uLow)
    have hden_pos : (0 : ℤ) < 40 * (uLow : ℤ) * (uLow : ℤ) * (uLow : ℤ) := by positivity
    have hcd := div_le_div_of_nonneg_right
      (le_ceilDiv_real ((20 * (uLow : ℤ) * (uLow : ℤ) + 10 * (uLow : ℤ) + 13) * SCALE) hden_pos) hS.le
    have hrew : (((20 * (uLow : ℤ) * (uLow : ℤ) + 10 * (uLow : ℤ) + 13) * SCALE : ℤ) : ℝ) /
        ((40 * (uLow : ℤ) * (uLow : ℤ) * (uLow : ℤ) : ℤ) : ℝ) / (SCALE : ℝ) =
        1 / (2 * (uLow : ℝ)) + 1 / (4 * (uLow : ℝ) ^ 2) + 13 / (40 * (uLow : ℝ) ^ 3) := by
      push_cast; field_simp [hS.ne', hu_pos.ne']; ring
    have hcast : ((ceilDiv ((20 * (uLow : ℤ) * (uLow : ℤ) + 10 * (uLow : ℤ) + 13) * SCALE)
          (40 * (uLow : ℤ) * (uLow : ℤ) * (uLow : ℤ)) + 1 : ℤ) : ℝ) / (SCALE : ℝ) =
        (ceilDiv ((20 * (uLow : ℤ) * (uLow : ℤ) + 10 * (uLow : ℤ) + 13) * SCALE)
          (40 * (uLow : ℤ) * (uLow : ℤ) * (uLow : ℤ)) : ℝ) / (SCALE : ℝ) + 1 / (SCALE : ℝ) := by push_cast; ring
    rw [hrew] at hcd; rw [hcast]
    have hpos1 : 0 ≤ 1 / (4 * (uLow : ℝ) ^ 2) + 13 / (40 * (uLow : ℝ) ^ 3) + 1 / (SCALE : ℝ) := by positivity
    linarith only [hcd, hpos1]
  have hremF_le_exp : (remF : ℝ) / (SCALE : ℝ) ≤
      (pMomFloor10 rLow : ℝ) / (SCALE : ℝ) * Real.exp (-2 * (diffUR : ℝ)) := by
    have hpF_nn : (0 : ℝ) ≤ (pMomFloor10 rLow : ℝ) / (SCALE : ℝ) :=
      div_nonneg (by exact_mod_cast pMomFloor10_nonneg rLow) hS.le
    dsimp [remF]
    by_cases hd12 : Nat.ble diffUR 12 = true
    · simp only [hd12, ↓reduceIte]
      have hd_le12 : diffUR ≤ 12 := Nat.ble_eq.mp hd12
      have hed := div_le_div_of_nonneg_right (ediv_real_le (pMomFloor10 rLow * getListIntD gs.expNegEven13 diffUR) hS_posZ) hS.le
      have hrew : ((pMomFloor10 rLow * getListIntD gs.expNegEven13 diffUR : ℤ) : ℝ) / (SCALE : ℝ) / (SCALE : ℝ) =
          ((pMomFloor10 rLow : ℝ) / (SCALE : ℝ)) * ((getListIntD gs.expNegEven13 diffUR : ℝ) / (SCALE : ℝ)) := by
        push_cast; ring
      have he_le : (getListIntD gs.expNegEven13 diffUR : ℝ) / (SCALE : ℝ) ≤ Real.exp (-2 * (diffUR : ℝ)) := by
        rw [hexp13_eq, getListIntD_map_range (by omega : diffUR < 14)]
        have hm := (expNegI_mem (num := 2 * diffUR) (den := 1) (by decide)).1
        have harg : -(((2 * diffUR : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) = -2 * (diffUR : ℝ) := by push_cast; ring
        rwa [harg] at hm
      exact hed.trans (hrew.le.trans (mul_le_mul_of_nonneg_left he_le hpF_nn))
    · simp only [hd12, Bool.false_eq_true, ↓reduceIte, Int.cast_zero, zero_div]
      exact mul_nonneg hpF_nn (Real.exp_pos _).le
  have hremF_sixth : diffUR ≤ 12 → (remF : ℝ) / (SCALE : ℝ) ≤ (1 / 6 : ℝ) * (1 / (2 * (rLow : ℝ))) := fun _ => by
    have hr300R : (300 : ℝ) ≤ (rLow : ℝ) := by exact_mod_cast hrLow300
    have hpF_le : (pMomFloor10 rLow : ℝ) / (SCALE : ℝ) ≤ (602 / 600 : ℝ) * (1 / (2 * (rLow : ℝ))) := by
      unfold pMomFloor10; dsimp only
      split_ifs with hneg
      · simp only [Int.cast_zero, zero_div]; positivity
      · have hden_pos : (0 : ℤ) < 4 * (rLow : ℤ) * (rLow : ℤ) * (rLow : ℤ) := by positivity
        have hed := div_le_div_of_nonneg_right (ediv_real_le ((2 * (rLow : ℤ) * (rLow : ℤ) + (rLow : ℤ) + 1) * SCALE) hden_pos) hS.le
        have hrew : (((2 * (rLow : ℤ) * (rLow : ℤ) + (rLow : ℤ) + 1) * SCALE : ℤ) : ℝ) /
            ((4 * (rLow : ℤ) * (rLow : ℤ) * (rLow : ℤ) : ℤ) : ℝ) / (SCALE : ℝ) =
            (2 * (rLow : ℝ) ^ 2 + (rLow : ℝ) + 1) / (4 * (rLow : ℝ) ^ 3) := by
          push_cast; field_simp [hS.ne', (by linarith : (rLow : ℝ) ≠ 0)]
        have hcast : ((((2 * (rLow : ℤ) * (rLow : ℤ) + (rLow : ℤ) + 1) * SCALE) /
              (4 * (rLow : ℤ) * (rLow : ℤ) * (rLow : ℤ)) - 1 : ℤ) : ℝ) / (SCALE : ℝ) ≤
            ((((2 * (rLow : ℤ) * (rLow : ℤ) + (rLow : ℤ) + 1) * SCALE) /
              (4 * (rLow : ℤ) * (rLow : ℤ) * (rLow : ℤ)) : ℤ) : ℝ) / (SCALE : ℝ) := by
          apply div_le_div_of_nonneg_right _ hS.le; push_cast; linarith
        have hpol : (2 * (rLow : ℝ) ^ 2 + (rLow : ℝ) + 1) / (4 * (rLow : ℝ) ^ 3) ≤
            (602 / 600 : ℝ) * (1 / (2 * (rLow : ℝ))) := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have hcub : (0 : ℝ) ≤ ((rLow : ℝ) - 300) * (rLow : ℝ) ^ 2 :=
            mul_nonneg (by linarith) (sq_nonneg _)
          nlinarith [hr300R, sq_nonneg (rLow : ℝ), hcub]
        exact hcast.trans (hed.trans (hrew.le.trans hpol))
    have hexp_le : Real.exp (-2 * (diffUR : ℝ)) ≤ 1 / 7 := by
      have hd1 : (1 : ℝ) ≤ (diffUR : ℝ) := by exact_mod_cast hdiffUR_ge1
      have h1 : Real.exp (-2 * (diffUR : ℝ)) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
      have h2 : (7 : ℝ) ≤ Real.exp 2 := by
        have he1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        calc (7 : ℝ) ≤ (2.7 : ℝ) ^ 2 := by norm_num
          _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) he1 2
          _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      have h3 : Real.exp (-2) ≤ 1 / 7 := by rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h2
      exact h1.trans h3
    calc (remF : ℝ) / (SCALE : ℝ)
        ≤ ((pMomFloor10 rLow : ℝ) / (SCALE : ℝ)) * Real.exp (-2 * (diffUR : ℝ)) := hremF_le_exp
      _ ≤ ((602 / 600 : ℝ) * (1 / (2 * (rLow : ℝ)))) * (1 / 7 : ℝ) :=
          mul_le_mul hpF_le hexp_le (Real.exp_pos _).le (by positivity)
      _ ≤ (1 / 6 : ℝ) * (1 / (2 * (rLow : ℝ))) := by
          have hnn : (0 : ℝ) ≤ 1 / (2 * (rLow : ℝ)) := by positivity
          nlinarith
  have hkept_gt_remF : (remF : ℝ) / (SCALE : ℝ) < (kept : ℝ) / (SCALE : ℝ) := by
    by_cases hd12 : diffUR ≤ 12
    · have hqr_gt : (qLow : ℝ) + (rLow : ℝ) < Real.log (q : ℝ) + Real.log (r : ℝ) := add_lt_add ((Real.lt_log_iff_exp_lt hq_pos).mpr hq_gt) ((Real.lt_log_iff_exp_lt hr_pos).mpr hr_gt)
      have hqr_lt_sumJK : qLow + rLow < sumJK := by
        have : ((qLow + rLow : ℕ) : ℝ) < (sumJK : ℝ) := by push_cast; linarith only [hqr_gt, hqr_hi]
        exact_mod_cast this
      have huLow_le : uLow ≤ rLow + 12 := by
        dsimp [uLow]; split_ifs with h
        · omega
        · dsimp [diffUR, uHigh] at hd12; omega
      have huLow_ratio : (25 / 26 : ℝ) * (1 / (2 * (rLow : ℝ))) ≤ 1 / (2 * (uLow : ℝ)) := by
        have h1 : (uLow : ℝ) ≤ (26 / 25 : ℝ) * (rLow : ℝ) := by
          have : (rLow : ℝ) ≥ 300 := by exact_mod_cast hrLow300
          have : (uLow : ℝ) ≤ (rLow : ℝ) + 12 := by exact_mod_cast huLow_le
          linarith
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      have h1 := hremF_sixth hd12
      have hpos : (0 : ℝ) < 1 / (2 * (rLow : ℝ)) := by positivity
      linarith only [h1, huLow_ratio, hkept_ge, hpos]
    · have hrem0 : remF = 0 := by
        have hbf : Nat.ble diffUR 12 = false := Bool.eq_false_iff.mpr fun h => hd12 (Nat.ble_eq.mp h)
        dsimp [remF]; rw [hbf]; rfl
      rw [hrem0, Int.cast_zero, zero_div]
      exact lt_of_lt_of_le (by positivity) hkept_ge
  have hblt : bltInt remF kept = true := by
    rw [bltInt_eq, decide_eq_true_eq]
    have hltR : (remF : ℝ) < (kept : ℝ) := by
      have := mul_lt_mul_of_pos_right hkept_gt_remF hS
      rwa [div_mul_cancel₀ _ hS.ne', div_mul_cancel₀ _ hS.ne'] at this
    exact_mod_cast hltR
  refine ⟨hblt, ?_⟩
  by_cases hempty : Nat.floor (U₀ * Real.exp Δ) ≤ r
  · rw [Finset.Ioc_eq_empty (not_lt.mpr hempty), Finset.filter_empty, Finset.sum_empty]
    have hdiff_nn : (0 : ℝ) ≤ ((kept - remF : ℤ) : ℝ) / (SCALE : ℝ) := by
      apply div_nonneg _ hS.le
      have hlt : remF < kept := by simpa [bltInt_eq] using hblt
      exact_mod_cast (by omega : 0 ≤ kept - remF)
    exact mul_nonneg (mul_nonneg hU₀_pos.le hdiff_nn) (Real.exp_pos _).le
  push Not at hempty
  have hU_exp_gt_r : (r : ℝ) < U₀ * Real.exp Δ :=
    (Nat.cast_lt.mpr hempty).trans_le (Nat.floor_le (mul_nonneg hU₀_pos.le (Real.exp_pos _).le))
  have hlogU_gt : (rLow : ℝ) - Δ < Real.log U₀ := by
    have h1 := Real.log_lt_log hr_pos hU_exp_gt_r
    rw [Real.log_mul hU₀_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
    have h2 : (rLow : ℝ) < Real.log (r : ℝ) := (Real.lt_log_iff_exp_lt hr_pos).mpr hr_gt
    linarith
  have hlogU_ge_a : (a : ℝ) - (sumJK : ℝ) ≤ Real.log U₀ := by
    have hlogU : Real.log U₀ = Real.log (N : ℝ) - (Real.log (q : ℝ) + Real.log (r : ℝ)) := by
      dsimp [U₀]; rw [Real.log_div hNR.ne' (mul_pos hq_pos hr_pos).ne', Real.log_mul hq_pos.ne' hr_pos.ne']
    linarith only [hlogU, hlogN_lo, hqr_hi]
  have hlogU60 : (60 : ℝ) ≤ Real.log U₀ := by
    have hr300R : (300 : ℝ) ≤ (rLow : ℝ) := by exact_mod_cast hrLow300
    dsimp [Δ] at hlogU_gt; linarith
  set M₀ := Nat.floor U₀
  set M₁ := Nat.floor (U₀ * Real.exp Δ)
  have hsub_split : (Finset.Ioc r M₁).filter Nat.Prime ⊆
      (Finset.Ioc r M₀).filter Nat.Prime ∪ (Finset.Ioc M₀ M₁).filter Nat.Prime := fun s hs => by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc] at hs ⊢
    by_cases hsm : s ≤ M₀
    · exact Or.inl ⟨⟨hs.1.1, hsm⟩, hs.2⟩
    · exact Or.inr ⟨⟨by omega, hs.1.2⟩, hs.2⟩
  have hkern_nn : ∀ s : ℕ, 0 ≤ (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re := fun s => by
    unfold logSmoothLinearKernelC
    split_ifs with h1 h2 h3
    · exact h1.le
    · rw [Complex.ofReal_re]
      have hlog_le : Real.log (((q * r * s : ℕ) : ℝ) / (N : ℝ)) ≤ Δ := by
        have := Real.log_le_log h1 h3; rwa [Real.log_exp] at this
      exact mul_nonneg h1.le (sub_nonneg.mpr ((div_le_one hΔ_pos).mpr hlog_le))
    · simp
    · simp
  have harg_eq : ∀ s : ℕ, ((q * r * s : ℕ) : ℝ) / (N : ℝ) = (s : ℝ) / U₀ := fun s => by
    dsimp [U₀]; push_cast; field_simp [hNR.ne', hq_pos.ne', hr_pos.ne']
  have hsplit_sum :
      (∑ s ∈ (Finset.Ioc r M₁).filter Nat.Prime, (logSmoothLinearKernelC Δ (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re) ≤
      (∑ s ∈ (Finset.Ioc r M₀).filter Nat.Prime, (logSmoothLinearKernelC Δ ((s : ℝ) / U₀)).re) +
      (∑ s ∈ (Finset.Ioc M₀ M₁).filter Nat.Prime, (logSmoothLinearKernelC Δ ((s : ℝ) / U₀)).re) := by
    simp_rw [harg_eq]
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_split fun s _ _ => ?_).trans
      (sum_union_le_add _ _ _ fun s _ => ?_)
    · rw [← harg_eq]; exact hkern_nn s
    · rw [← harg_eq]; exact hkern_nn s
  have hpartA :
      (∑ s ∈ (Finset.Ioc r M₀).filter Nat.Prime, (logSmoothLinearKernelC Δ ((s : ℝ) / U₀)).re) ≤
      U₀ * (((kept - remF : ℤ) : ℝ) / (SCALE : ℝ)) := by
    by_cases hrM : M₀ ≤ r
    · rw [Finset.Ioc_eq_empty (not_lt.mpr hrM), Finset.filter_empty, Finset.sum_empty]
      have hlt : remF < kept := by simpa [bltInt_eq] using hblt
      exact mul_nonneg hU₀_pos.le (div_nonneg (by exact_mod_cast (by omega : 0 ≤ kept - remF)) hS.le)
    push Not at hrM
    have hr_lt_U₀ : (r : ℝ) < U₀ := (Nat.cast_lt.mpr hrM).trans_le (Nat.floor_le hU₀_pos.le)
    have hlogU_ge_rLow : (rLow : ℝ) ≤ Real.log U₀ :=
      ((Real.lt_log_iff_exp_lt hr_pos).mpr hr_gt).le.trans (Real.log_le_log hr_pos hr_lt_U₀.le)
    have hlogU_ge_uLow : (uLow : ℝ) ≤ Real.log U₀ := by
      dsimp [uLow]; split_ifs with h
      · exact hlogU_ge_rLow
      · have hnot : ¬ (a ≤ sumJK + rLow) := fun hm => h (Nat.ble_eq.mpr hm)
        rw [Nat.cast_sub (by omega : sumJK ≤ a)]; exact hlogU_ge_a
    have hA_eq : ∑ s ∈ (Finset.Ioc r M₀).filter Nat.Prime, (logSmoothLinearKernelC Δ ((s : ℝ) / U₀)).re =
        (∑ s ∈ (Finset.Ioc r M₀).filter Nat.Prime, (s : ℝ)) / U₀ := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hsI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hs).1
      have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (Finset.mem_filter.mp hs).2.pos
      have hs_le1 : (s : ℝ) / U₀ ≤ 1 := (div_le_one hU₀_pos).mpr ((Nat.cast_le.mpr hsI.2).trans (Nat.floor_le hU₀_pos.le))
      unfold logSmoothLinearKernelC
      simp [div_pos hs_pos hU₀_pos, hs_le1]
    rw [hA_eq, div_le_iff₀ hU₀_pos]
    have hfl_le_r : Nat.floor (Real.exp (rLow : ℝ)) ≤ r := Nat.floor_le_of_le hr_gt.le
    have hdisj : Disjoint ((Finset.Icc 2 (Nat.floor (Real.exp (rLow : ℝ)))).filter Nat.Prime)
        ((Finset.Ioc r M₀).filter Nat.Prime) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    have hsub_M0 : (Finset.Icc 2 (Nat.floor (Real.exp (rLow : ℝ)))).filter Nat.Prime ∪
        (Finset.Ioc r M₀).filter Nat.Prime ⊆ (Finset.Icc 2 M₀).filter Nat.Prime := fun p hp => by
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp ⊢
      rcases hp with ⟨⟨h1, h2⟩, hpr⟩ | ⟨⟨h1, h2⟩, hpr⟩
      · exact ⟨⟨h1, by omega⟩, hpr⟩
      · exact ⟨⟨hpr.two_le, h2⟩, hpr⟩
    have hsum_add :
        (∑ p ∈ (Finset.Icc 2 (Nat.floor (Real.exp (rLow : ℝ)))).filter Nat.Prime, (p : ℝ)) +
        (∑ p ∈ (Finset.Ioc r M₀).filter Nat.Prime, (p : ℝ)) ≤
        ∑ p ∈ (Finset.Icc 2 M₀).filter Nat.Prime, (p : ℝ) := by
      rw [← Finset.sum_union hdisj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub_M0 fun _ _ _ => Nat.cast_nonneg _
    have hhi := sum_primes_le_pMomCeil10 hGRH (by omega : 60 ≤ uLow) hlogU_ge_uLow hU₀_pos
    have hlo := pMomFloor10_le_sum_primes hGRH (by omega : 60 ≤ rLow)
    have hU₀_le_uHigh : U₀ ≤ Real.exp (uHigh : ℝ) := by
      have hlogU_le : Real.log U₀ ≤ (uHigh : ℝ) := by
        have hlogU : Real.log U₀ = Real.log (N : ℝ) - (Real.log (q : ℝ) + Real.log (r : ℝ)) := by
          dsimp [U₀]; rw [Real.log_div hNR.ne' (mul_pos hq_pos hr_pos).ne', Real.log_mul hq_pos.ne' hr_pos.ne']
        have hqr_gt : (qLow : ℝ) + (rLow : ℝ) < Real.log (q : ℝ) + Real.log (r : ℝ) := add_lt_add ((Real.lt_log_iff_exp_lt hq_pos).mpr hq_gt) ((Real.lt_log_iff_exp_lt hr_pos).mpr hr_gt)
        have huHigh_cast : (uHigh : ℝ) = (b : ℝ) - (qLow : ℝ) - (rLow : ℝ) := by
          dsimp [uHigh]; rw [Nat.cast_sub (by omega : rLow ≤ b - qLow), Nat.cast_sub (by omega : qLow ≤ b)]
        linarith only [hlogU, hlogN_hi, hqr_gt, huHigh_cast]
      exact (Real.log_le_iff_le_exp hU₀_pos).mp hlogU_le
    have hrem_sq : U₀ ^ 2 * ((remF : ℝ) / (SCALE : ℝ)) ≤
        Real.exp (rLow : ℝ) ^ 2 * ((pMomFloor10 rLow : ℝ) / (SCALE : ℝ)) := by
      have hexp_rel : U₀ ^ 2 * Real.exp (-2 * (diffUR : ℝ)) ≤ Real.exp (rLow : ℝ) ^ 2 := by
        have h1 : U₀ ^ 2 ≤ Real.exp (uHigh : ℝ) ^ 2 := pow_le_pow_left₀ hU₀_pos.le hU₀_le_uHigh 2
        calc U₀ ^ 2 * Real.exp (-2 * (diffUR : ℝ))
            ≤ Real.exp (uHigh : ℝ) ^ 2 * Real.exp (-2 * (diffUR : ℝ)) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ = Real.exp (2 * ((uHigh : ℝ) - (diffUR : ℝ))) := by
              rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
          _ = Real.exp (rLow : ℝ) ^ 2 := by
              rw [← Real.exp_nat_mul]; congr 1
              have hcast : (diffUR : ℝ) = (uHigh : ℝ) - (rLow : ℝ) := by
                dsimp [diffUR]; rw [Nat.cast_sub (by dsimp [uHigh]; omega)]
              rw [hcast]; push_cast; ring
      have hpF_nn : (0 : ℝ) ≤ (pMomFloor10 rLow : ℝ) / (SCALE : ℝ) :=
        div_nonneg (by exact_mod_cast pMomFloor10_nonneg rLow) hS.le
      calc U₀ ^ 2 * ((remF : ℝ) / (SCALE : ℝ))
          ≤ U₀ ^ 2 * ((pMomFloor10 rLow : ℝ) / (SCALE : ℝ) * Real.exp (-2 * (diffUR : ℝ))) :=
            mul_le_mul_of_nonneg_left hremF_le_exp (sq_nonneg U₀)
        _ = (U₀ ^ 2 * Real.exp (-2 * (diffUR : ℝ))) * ((pMomFloor10 rLow : ℝ) / (SCALE : ℝ)) := by ring
        _ ≤ Real.exp (rLow : ℝ) ^ 2 * ((pMomFloor10 rLow : ℝ) / (SCALE : ℝ)) :=
            mul_le_mul_of_nonneg_right hexp_rel hpF_nn
    have hcast_diff : U₀ * (((kept - remF : ℤ) : ℝ) / (SCALE : ℝ)) * U₀ =
        U₀ ^ 2 * ((kept : ℝ) / (SCALE : ℝ)) - U₀ ^ 2 * ((remF : ℝ) / (SCALE : ℝ)) := by push_cast; ring
    rw [hcast_diff]
    linarith only [hsum_add, hhi, hlo, hrem_sq]
  have hpartB_tail := sum_logSmoothLinear_tail_le hGRH hU₀_pos hlogU60
  have hpartB_dom : (6 / 10000 : ℝ) / Real.log U₀ ≤
      (((kept - remF : ℤ) : ℝ) / (SCALE : ℝ)) * (Real.exp (2 * Δ) - 1) := by
    have hexp_ge : 2 * Δ ≤ Real.exp (2 * Δ) - 1 := by linarith [Real.add_one_le_exp (2 * Δ)]
    have hdiff_lb : (3 / 4 : ℝ) * (1 / (2 * Real.log U₀)) ≤ (((kept - remF : ℤ) : ℝ) / (SCALE : ℝ)) := by
      have hcast : (((kept - remF : ℤ) : ℝ) / (SCALE : ℝ)) = (kept : ℝ) / (SCALE : ℝ) - (remF : ℝ) / (SCALE : ℝ) := by
        push_cast; ring
      rw [hcast]
      by_cases hd12 : diffUR ≤ 12
      · have hqr_gt : (qLow : ℝ) + (rLow : ℝ) < Real.log (q : ℝ) + Real.log (r : ℝ) := add_lt_add ((Real.lt_log_iff_exp_lt hq_pos).mpr hq_gt) ((Real.lt_log_iff_exp_lt hr_pos).mpr hr_gt)
        have hqr_lt_sumJK : qLow + rLow < sumJK := by
          have : ((qLow + rLow : ℕ) : ℝ) < (sumJK : ℝ) := by push_cast; linarith only [hqr_gt, hqr_hi]
          exact_mod_cast this
        have huLow_le : uLow ≤ rLow + 12 := by
          dsimp [uLow]; split_ifs with h
          · omega
          · dsimp [diffUR, uHigh] at hd12; omega
        have hr300R : (300 : ℝ) ≤ (rLow : ℝ) := by exact_mod_cast hrLow300
        have h26 : (uLow : ℝ) ≤ (26 / 25 : ℝ) * (rLow : ℝ) := by
          have : (uLow : ℝ) ≤ (rLow : ℝ) + 12 := by exact_mod_cast huLow_le
          linarith
        have hratio1 : (25 / 26 : ℝ) * (1 / (2 * (rLow : ℝ))) ≤ 1 / (2 * (uLow : ℝ)) := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
        have hrem1 := hremF_sixth hd12
        have hlogU_ratio : (299 / 300 : ℝ) * (rLow : ℝ) ≤ Real.log U₀ := by dsimp [Δ] at hlogU_gt; linarith
        have hratio2 : (299 / 300 : ℝ) * (1 / (2 * Real.log U₀)) ≤ 1 / (2 * (rLow : ℝ)) := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
        have hpos : 0 ≤ 1 / (2 * Real.log U₀) := by positivity
        linarith only [hkept_ge, hratio1, hrem1, hratio2, hpos]
      · have hrem0 : remF = 0 := by
          have hbf : Nat.ble diffUR 12 = false := Bool.eq_false_iff.mpr fun h => hd12 (Nat.ble_eq.mp h)
          dsimp [remF]; rw [hbf]; rfl
        rw [hrem0, Int.cast_zero, zero_div, sub_zero]
        have huLow_le_log : (uLow : ℝ) ≤ Real.log U₀ + Δ := by
          dsimp [uLow]; split_ifs with h
          · linarith only [hlogU_gt]
          · have hnot : ¬ (a ≤ sumJK + rLow) := fun hm => h (Nat.ble_eq.mpr hm)
            rw [Nat.cast_sub (by omega : sumJK ≤ a)]; linarith only [hlogU_ge_a, hΔ_pos]
        have h43 : (uLow : ℝ) ≤ (4 / 3 : ℝ) * Real.log U₀ := by dsimp [Δ] at huLow_le_log; linarith
        have hratio : (3 / 4 : ℝ) * (1 / (2 * Real.log U₀)) ≤ 1 / (2 * (uLow : ℝ)) := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
        exact hratio.trans hkept_ge
    have hdiff_nn_R : (0 : ℝ) ≤ (((kept - remF : ℤ) : ℝ) / (SCALE : ℝ)) := by
      have hlt : remF < kept := by simpa [bltInt_eq] using hblt
      exact div_nonneg (by exact_mod_cast (by omega : 0 ≤ kept - remF)) hS.le
    have hmul := mul_le_mul hdiff_lb hexp_ge (by positivity) hdiff_nn_R
    have hnum : (6 / 10000 : ℝ) / Real.log U₀ ≤ (3 / 4 : ℝ) * (1 / (2 * Real.log U₀)) * (2 * Δ) := by
      dsimp [Δ]; field_simp [(by linarith : Real.log U₀ ≠ 0)]; norm_num
    exact hnum.trans hmul
  have hpartB :
      (∑ s ∈ (Finset.Ioc M₀ M₁).filter Nat.Prime, (logSmoothLinearKernelC Δ ((s : ℝ) / U₀)).re) ≤
      U₀ * (((kept - remF : ℤ) : ℝ) / (SCALE : ℝ)) * (Real.exp (2 * Δ) - 1) := by
    calc _ ≤ U₀ * ((6 / 10000 : ℝ) / Real.log U₀) := hpartB_tail
      _ ≤ U₀ * ((((kept - remF : ℤ) : ℝ) / (SCALE : ℝ)) * (Real.exp (2 * Δ) - 1)) :=
          mul_le_mul_of_nonneg_left hpartB_dom hU₀_pos.le
      _ = _ := by ring
  linarith only [hsplit_sum, hpartA, hpartB]

noncomputable def coarseWindowTotalWeight (N : ℕ) (wins : List CoarseWindowU) (S_sw : FinDivSieve N) : ℝ :=
  (wins.map fun w =>
    (1 / (w.facDen : ℝ)) *
      ∑ q ∈ coarseWinQ N w, ∑ r ∈ coarseWinR N w, ∑ s ∈ coarseWinS N w,
        coarseWinWS w s *
          (logSmoothLinearKernelC (1 / 1000 : ℝ) (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re *
          S_sw.eval (Int.natAbs ((N : ℤ) - ((q * r * s : ℕ) : ℤ)))).sum

noncomputable def coarseWindowPrincipalSum (N : ℕ) (wins : List CoarseWindowU) (S_sw : FinDivSieve N) : ℝ :=
  (wins.map fun w =>
    (1 / (w.facDen : ℝ)) *
      ∑ q ∈ coarseWinQ N w, ∑ r ∈ coarseWinR N w, ∑ s ∈ coarseWinS N w,
        coarseWinWS w s *
          (logSmoothLinearKernelC (1 / 1000 : ℝ) (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re *
          S_sw.mainNotDvd q).sum

theorem coarseWindowTotalWeight_le_principal_add_nonprincipal
    {N : ℕ} {wins : List CoarseWindowU} {S_sw : FinDivSieve N}
    (hcopRS : ∀ w ∈ wins, ∀ d ∈ S_sw.supp,
      (∀ r ∈ coarseWinR N w, Nat.Coprime r d) ∧ (∀ s ∈ coarseWinS N w, Nat.Coprime s d)) :
    coarseWindowTotalWeight N wins S_sw ≤
      coarseWindowPrincipalSum N wins S_sw +
      (wins.map fun w => (1 / (w.facDen : ℝ)) * ‖coarseWinNonPrincipalSum N w S_sw‖).sum := by
  have hsingle : ∀ w ∈ wins,
      (∑ q ∈ coarseWinQ N w, ∑ r ∈ coarseWinR N w, ∑ s ∈ coarseWinS N w,
        coarseWinWS w s *
          (logSmoothLinearKernelC (1 / 1000 : ℝ) (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re *
          S_sw.eval (Int.natAbs ((N : ℤ) - ((q * r * s : ℕ) : ℤ)))) =
      (∑ q ∈ coarseWinQ N w, ∑ r ∈ coarseWinR N w, ∑ s ∈ coarseWinS N w,
        coarseWinWS w s *
          (logSmoothLinearKernelC (1 / 1000 : ℝ) (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re *
          S_sw.mainNotDvd q) +
      (coarseWinNonPrincipalSum N w S_sw).re := fun w hw => by
    have hkern_im : ∀ u : ℝ, (logSmoothLinearKernelC (1 / 1000 : ℝ) u).im = 0 := fun u => by
      unfold logSmoothLinearKernelC; split_ifs <;> simp
    have hC_eq :
        ((∑ q ∈ coarseWinQ N w, ∑ r ∈ coarseWinR N w, ∑ s ∈ coarseWinS N w,
          coarseWinWS w s *
            (logSmoothLinearKernelC (1 / 1000 : ℝ) (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re *
            S_sw.eval (Int.natAbs ((N : ℤ) - ((q * r * s : ℕ) : ℤ))) : ℝ) : ℂ) =
        ((∑ q ∈ coarseWinQ N w, ∑ r ∈ coarseWinR N w, ∑ s ∈ coarseWinS N w,
          coarseWinWS w s *
            (logSmoothLinearKernelC (1 / 1000 : ℝ) (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re *
            S_sw.mainNotDvd q : ℝ) : ℂ) +
        coarseWinNonPrincipalSum N w S_sw := by
      unfold FinDivSieve.eval FinDivSieve.mainNotDvd coarseWinNonPrincipalSum totientInv
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, apply_ite Complex.ofReal, Complex.ofReal_one,
        Complex.ofReal_zero, Complex.ofReal_div, Complex.ofReal_natCast]
      have hre_C : ∀ u : ℝ, ((logSmoothLinearKernelC (1 / 1000 : ℝ) u).re : ℂ) = logSmoothLinearKernelC (1 / 1000 : ℝ) u := fun u =>
        Complex.ext rfl (by simp only [Complex.ofReal_im, hkern_im u])
      simp_rw [hre_C]
      have hswap_qrs : ∀ (g : ℕ → ℕ → ℕ → ℕ → ℂ),
          (∑ q ∈ coarseWinQ N w, ∑ r ∈ coarseWinR N w, ∑ s ∈ coarseWinS N w, ∑ d ∈ S_sw.supp, g q r s d) =
          ∑ d ∈ S_sw.supp, ∑ q ∈ coarseWinQ N w, ∑ r ∈ coarseWinR N w, ∑ s ∈ coarseWinS N w, g q r s d := fun g => by
        calc _ = ∑ q ∈ coarseWinQ N w, ∑ r ∈ coarseWinR N w, ∑ d ∈ S_sw.supp, ∑ s ∈ coarseWinS N w, g q r s d :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ q ∈ coarseWinQ N w, ∑ d ∈ S_sw.supp, ∑ r ∈ coarseWinR N w, ∑ s ∈ coarseWinS N w, g q r s d :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ d ∈ S_sw.supp, ∑ q ∈ coarseWinQ N w, ∑ r ∈ coarseWinR N w, ∑ s ∈ coarseWinS N w, g q r s d :=
                Finset.sum_comm
      have hterm_eq : ∀ q ∈ coarseWinQ N w, ∀ r ∈ coarseWinR N w, ∀ s ∈ coarseWinS N w, ∀ d ∈ S_sw.supp,
          (coarseWinWS w s : ℂ) * logSmoothLinearKernelC (1 / 1000 : ℝ) (((q * r * s : ℕ) : ℝ) / (N : ℝ)) *
            ((S_sw.wt d : ℂ) * if d ∣ Int.natAbs ((N : ℤ) - ((q * r * s : ℕ) : ℤ)) then (1 : ℂ) else 0) =
          (coarseWinWS w s : ℂ) * logSmoothLinearKernelC (1 / 1000 : ℝ) (((q * r * s : ℕ) : ℝ) / (N : ℝ)) *
            ((S_sw.wt d : ℂ) * if q ∣ d then (0 : ℂ) else 1 / (Nat.totient d : ℂ)) +
          (S_sw.wt d : ℂ) * (1 / (Nat.totient d : ℂ)) *
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
              χ (N : ZMod d)⁻¹ *
                ((coarseWinWS w s : ℂ) * χ ((q * r * s : ℕ) : ZMod d) *
                  logSmoothLinearKernelC (1 / 1000 : ℝ) (((q * r * s : ℕ) : ℝ) / (N : ℝ))) := fun q hq r hr s hs d hd => by
        have : NeZero d := ⟨(S_sw.hpos d hd).ne'⟩
        have hch := indicator_natAbs_sub_eq_char_sum (m := q * r * s) (S_sw.hcop d hd)
        have hcop_iff : Nat.Coprime (q * r * s) d ↔ ¬ q ∣ d := by
          have hq_pr : q.Prime := (Finset.mem_filter.mp hq).2.1
          have hrc := (hcopRS w hw d hd).1 r hr
          have hsc := (hcopRS w hw d hd).2 s hs
          constructor
          · intro hc hdvd
            have h1 := Nat.dvd_gcd (dvd_mul_of_dvd_left (dvd_mul_right q r) s) hdvd
            rw [hc.gcd_eq_one] at h1
            exact hq_pr.ne_one (Nat.eq_one_of_dvd_one h1)
          · intro hndvd
            exact ((hq_pr.coprime_iff_not_dvd.mpr hndvd).mul_left hrc).mul_left hsc
        have hcop_ite : (if Nat.Coprime (q * r * s) d then (1 : ℂ) else 0) =
            if q ∣ d then (0 : ℂ) else 1 := by
          by_cases hqd : q ∣ d
          · simp only [hqd, ↓reduceIte]
            split_ifs with hc
            · exact (hcop_iff.mp hc hqd).elim
            · rfl
          · simp only [hqd, ↓reduceIte]
            split_ifs with hc
            · rfl
            · exact (hc (hcop_iff.mpr hqd)).elim
        rw [hch, hcop_ite]
        have hite2 : (if q ∣ d then (0 : ℂ) else 1 / (Nat.totient d : ℂ)) =
            (1 / (Nat.totient d : ℂ)) * (if q ∣ d then (0 : ℂ) else 1) := by
          split_ifs <;> simp
        rw [hite2, mul_add, mul_add, mul_add]
        congr 1
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun χ _ => by ring
      have h1 :
          (∑ q ∈ coarseWinQ N w, ∑ r ∈ coarseWinR N w, ∑ s ∈ coarseWinS N w,
            (coarseWinWS w s : ℂ) * logSmoothLinearKernelC (1 / 1000 : ℝ) (((q * r * s : ℕ) : ℝ) / (N : ℝ)) *
              ∑ d ∈ S_sw.supp, (S_sw.wt d : ℂ) * if d ∣ Int.natAbs ((N : ℤ) - ((q * r * s : ℕ) : ℤ)) then (1 : ℂ) else 0) =
          (∑ q ∈ coarseWinQ N w, ∑ r ∈ coarseWinR N w, ∑ s ∈ coarseWinS N w,
            ∑ d ∈ S_sw.supp,
              (coarseWinWS w s : ℂ) * logSmoothLinearKernelC (1 / 1000 : ℝ) (((q * r * s : ℕ) : ℝ) / (N : ℝ)) *
                ((S_sw.wt d : ℂ) * if q ∣ d then (0 : ℂ) else 1 / (Nat.totient d : ℂ))) +
          (∑ q ∈ coarseWinQ N w, ∑ r ∈ coarseWinR N w, ∑ s ∈ coarseWinS N w,
            ∑ d ∈ S_sw.supp,
              (S_sw.wt d : ℂ) * (1 / (Nat.totient d : ℂ)) *
                ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
                  χ (N : ZMod d)⁻¹ *
                    ((coarseWinWS w s : ℂ) * χ ((q * r * s : ℕ) : ZMod d) *
                      logSmoothLinearKernelC (1 / 1000 : ℝ) (((q * r * s : ℕ) : ℝ) / (N : ℝ)))) := by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun r hr =>
          Finset.sum_congr rfl fun s hs => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun d hd => hterm_eq q hq r hr s hs d hd
      rw [h1]
      congr 1
      · refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ =>
          Finset.sum_congr rfl fun s _ => (Finset.mul_sum ..).symm
      · rw [hswap_qrs]
        refine Finset.sum_congr rfl fun d _ => ?_
        simp_rw [← Finset.mul_sum]
        congr 1
        have hswap_chi : ∀ (f : ℕ → ℕ → ℕ → DirichletCharacter ℂ d → ℂ),
            (∑ q ∈ coarseWinQ N w, ∑ r ∈ coarseWinR N w, ∑ s ∈ coarseWinS N w,
              ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1), f q r s χ) =
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
              ∑ q ∈ coarseWinQ N w, ∑ r ∈ coarseWinR N w, ∑ s ∈ coarseWinS N w, f q r s χ := fun f => by
          calc _ = ∑ q ∈ coarseWinQ N w, ∑ r ∈ coarseWinR N w,
                    ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
                      ∑ s ∈ coarseWinS N w, f q r s χ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ q ∈ coarseWinQ N w,
                  ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1),
                    ∑ r ∈ coarseWinR N w, ∑ s ∈ coarseWinS N w, f q r s χ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = _ := Finset.sum_comm
        rw [hswap_chi]
        refine Finset.sum_congr rfl fun χ _ => ?_
        simp_rw [← Finset.mul_sum]
    have := congrArg Complex.re hC_eq
    simpa only [Complex.ofReal_re, Complex.add_re] using this

  have hfold : ∀ ws : List CoarseWindowU,
      (∀ w ∈ ws,
        (∑ q ∈ coarseWinQ N w, ∑ r ∈ coarseWinR N w, ∑ s ∈ coarseWinS N w,
          coarseWinWS w s *
            (logSmoothLinearKernelC (1 / 1000 : ℝ) (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re *
            S_sw.eval (Int.natAbs ((N : ℤ) - ((q * r * s : ℕ) : ℤ)))) ≤
        (∑ q ∈ coarseWinQ N w, ∑ r ∈ coarseWinR N w, ∑ s ∈ coarseWinS N w,
          coarseWinWS w s *
            (logSmoothLinearKernelC (1 / 1000 : ℝ) (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re *
            S_sw.mainNotDvd q) +
        ‖coarseWinNonPrincipalSum N w S_sw‖) →
      (ws.map fun w => (1 / (w.facDen : ℝ)) *
        ∑ q ∈ coarseWinQ N w, ∑ r ∈ coarseWinR N w, ∑ s ∈ coarseWinS N w,
          coarseWinWS w s *
            (logSmoothLinearKernelC (1 / 1000 : ℝ) (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re *
            S_sw.eval (Int.natAbs ((N : ℤ) - ((q * r * s : ℕ) : ℤ)))).sum ≤
      (ws.map fun w => (1 / (w.facDen : ℝ)) *
        ∑ q ∈ coarseWinQ N w, ∑ r ∈ coarseWinR N w, ∑ s ∈ coarseWinS N w,
          coarseWinWS w s *
            (logSmoothLinearKernelC (1 / 1000 : ℝ) (((q * r * s : ℕ) : ℝ) / (N : ℝ))).re *
            S_sw.mainNotDvd q).sum +
      (ws.map fun w => (1 / (w.facDen : ℝ)) * ‖coarseWinNonPrincipalSum N w S_sw‖).sum := by
    intro ws
    induction ws with
    | nil => intro _; simp
    | cons w tl ih =>
      intro hall
      simp only [List.map_cons, List.sum_cons]
      have h1 := mul_le_mul_of_nonneg_left (hall w (List.mem_cons_self ..)) (by positivity : (0 : ℝ) ≤ 1 / (w.facDen : ℝ))
      have h2 := ih (fun w' hw' => hall w' (List.mem_cons_of_mem w hw'))
      linarith
  exact hfold wins fun w hw => by
    rw [hsingle w hw]
    exact add_le_add le_rfl (Complex.re_le_norm _)

theorem foldCoarseFamiliesCheckedDP_sLoU_le_sHiU
    {gs : CoarseSharedGrids} {envTab : CoarseEnvTab} {envs : List CoarseEnvEntry}
    (hEnvSz : envTab.size = envs.length) (hEnvs : checkCoarseEnvList gs envTab 0 envs = true)
    {c : CoarseCellCertDP} {fs : List CoarseFamilyWitness} {ws : List CoarseWindowU}
    {acc outSci : SciHi}
    (hfold : foldCoarseFamiliesCheckedDP gs envTab c fs ws acc = some outSci) :
    ∀ w ∈ ws, w.sLoU ≤ w.sHiU := by
  induction fs generalizing ws acc with
  | nil =>
    cases ws with
    | nil => intro w hw; simp at hw
    | cons _ _ => simp [foldCoarseFamiliesCheckedDP] at hfold
  | cons f fRest ih =>
    cases ws with
    | nil => simp [foldCoarseFamiliesCheckedDP] at hfold
    | cons w wRest =>
      unfold foldCoarseFamiliesCheckedDP at hfold
      dsimp only at hfold
      split_ifs at hfold with _ _
      cases hev : evalCoarseSingleEnv gs envTab c.b w.sLoU w.sHiU f.envIdx
          ((((f.q0.mul f.r0).mul c.m0.1).add (((f.qh.mul f.r0).add (f.q0.mul f.rh)).mul c.mHalf.1)).add ((f.qh.mul f.rh).mul c.m1.1))
          ((((f.q0.mul f.r0).mul c.m0.2).add (((f.qh.mul f.r0).add (f.q0.mul f.rh)).mul c.mHalf.2)).add ((f.qh.mul f.rh).mul c.m1.2)) with
      | none => simp [hev] at hfold
      | some intSci =>
        simp only [hev] at hfold
        have hw_le : w.sLoU ≤ w.sHiU := by
          unfold evalCoarseSingleEnv at hev
          cases hget : envTab.get f.envIdx with
          | none => simp [hget, Bind.bind, Option.bind] at hev
          | some e =>
            simp only [hget, Bind.bind, Option.bind] at hev
            split_ifs at hev with hbad1 _
            simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_ne_iff] at hbad1
            have hle := (checkCoarseEnvList_mem_of_get hEnvSz hEnvs hget).2.1
            rwa [hbad1.1.2, hbad1.2] at hle
        intro w' hw'
        rcases List.mem_cons.mp hw' with rfl | hmem
        · exact hw_le
        · exact ih hfold w' hmem

theorem buildCoarseFamilyWindows_props
    {N b step zBin yBin cutoff : ℕ}
    (hstep : 2 ≤ step) (hZ300 : 300 ≤ zBin * step) (hzy4 : zBin + 4 ≤ yBin)
    (hy_le_b : yBin * step ≤ b)
    (hb57600 : b ≤ 57600) (hcut_lt_y : cutoff * step + 1 ≤ yBin * step)
    {S_sw : FinDivSieve N}
    (hS_pr : S_sw.primesIn (allOddSievePrimes N (Real.exp ((cutoff * step : ℕ) : ℝ))))
    (hsLe : ∀ w ∈ buildCoarseFamilyWindows b step zBin yBin, w.sLoU ≤ w.sHiU) :
    let wins := buildCoarseFamilyWindows b step zBin yBin
    wins.length ≤ 8 ∧
    ∀ w ∈ wins,
      0 < w.facDen ∧
      100000 * zBin * step ≤ w.qLoU ∧
      100000 * yBin * step ≤ w.rLoU ∧
      100000 * yBin * step - 1 ≤ w.sLoU ∧
      w.qHiU ≤ 100000 * b + 100 ∧
      w.rHiU ≤ 100000 * b + 100 ∧
      w.sHiU ≤ 100000 * b + 100 ∧
      6000000 ≤ w.qLoU ∧ w.qHiU < 2 ^ 20 * w.qLoU ∧ w.qHiU ≤ 6553600000 ∧
      6000000 ≤ w.rLoU ∧ w.rHiU < 2 ^ 20 * w.rLoU ∧ w.rHiU ≤ 6553600000 ∧
      30100000 ≤ w.sLoU ∧ w.sHiU + 1000 ≤ 2 ^ 20 * (w.sLoU - 1000) ∧
      (∀ d ∈ S_sw.supp,
        (∀ r ∈ coarseWinR N w, Nat.Coprime r d) ∧ (∀ s ∈ coarseWinS N w, Nat.Coprime s d)) := by
  intro wins
  have hy308 : 308 ≤ yBin * step := by nlinarith
  have hcop_gt_Zc : ∀ (d p : ℕ), d ∈ S_sw.supp → p.Prime →
      Real.exp ((cutoff * step : ℕ) : ℝ) < (p : ℝ) → Nat.Coprime p d := by
    intro d p hd hp hgt
    refine hp.coprime_iff_not_dvd.mpr fun hdvd => ?_
    have hmem := hS_pr d hd p hp hdvd
    simp only [allOddSievePrimes, Finset.mem_filter, Finset.mem_Ioc] at hmem
    have hle : (p : ℝ) ≤ Real.exp ((cutoff * step : ℕ) : ℝ) :=
      (Nat.cast_le.mpr hmem.1.2).trans (Nat.floor_le (Real.exp_pos _).le)
    linarith
  have hcop_of_lo : ∀ w : CoarseWindowU, 100000 * yBin * step ≤ w.rLoU → 100000 * yBin * step - 1 ≤ w.sLoU →
      ∀ d ∈ S_sw.supp, (∀ r ∈ coarseWinR N w, Nat.Coprime r d) ∧ (∀ s ∈ coarseWinS N w, Nat.Coprime s d) := by
    intro w hrLo hsLo d hd
    have hcut_lt_yR : ((cutoff * step : ℕ) : ℝ) + 1 ≤ ((yBin * step : ℕ) : ℝ) := by exact_mod_cast hcut_lt_y
    refine ⟨fun r hr => ?_, fun s hs => ?_⟩
    · have hrI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1
      have hpr := (Finset.mem_filter.mp hr).2.1
      have hgt_r : Real.exp ((w.rLoU : ℝ) / 100000) < (r : ℝ) :=
        (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hrI.1)
      have hle_exp : Real.exp ((cutoff * step : ℕ) : ℝ) ≤ Real.exp ((w.rLoU : ℝ) / 100000) := by
        apply Real.exp_le_exp.mpr
        have hrLoR : (100000 : ℝ) * ((yBin * step : ℕ) : ℝ) ≤ (w.rLoU : ℝ) := by
          have : 100000 * (yBin * step) ≤ w.rLoU := by rw [← Nat.mul_assoc]; exact hrLo
          exact_mod_cast this
        linarith
      exact hcop_gt_Zc d r hd hpr (lt_of_le_of_lt hle_exp hgt_r)
    · have hsI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hs).1
      have hpr := (Finset.mem_filter.mp hs).2.1
      have hgt_s : Real.exp ((w.sLoU : ℝ) / 100000 - 1 / 100) < (s : ℝ) :=
        (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hsI.1)
      have hle_exp : Real.exp ((cutoff * step : ℕ) : ℝ) ≤ Real.exp ((w.sLoU : ℝ) / 100000 - 1 / 100) := by
        apply Real.exp_le_exp.mpr
        have hsLoR : (100000 : ℝ) * ((yBin * step : ℕ) : ℝ) - 1 ≤ (w.sLoU : ℝ) := by
          have h1 : 100000 * (yBin * step) ≤ w.sLoU + 1 := by
            rw [← Nat.mul_assoc]; omega
          have h2 : (100000 : ℝ) * ((yBin * step : ℕ) : ℝ) ≤ (w.sLoU : ℝ) + 1 := by exact_mod_cast h1
          linarith
        linarith
      exact hcop_gt_Zc d s hd hpr (lt_of_le_of_lt hle_exp hgt_s)
  have hmk : ∀ w : CoarseWindowU, 0 < w.facDen →
      100000 * zBin * step ≤ w.qLoU → 100000 * yBin * step ≤ w.rLoU → 100000 * yBin * step - 1 ≤ w.sLoU →
      w.qHiU ≤ 100000 * b + 100 → w.rHiU ≤ 100000 * b + 100 → w.sHiU ≤ 100000 * b + 100 →
      0 < w.facDen ∧
      100000 * zBin * step ≤ w.qLoU ∧ 100000 * yBin * step ≤ w.rLoU ∧ 100000 * yBin * step - 1 ≤ w.sLoU ∧
      w.qHiU ≤ 100000 * b + 100 ∧ w.rHiU ≤ 100000 * b + 100 ∧ w.sHiU ≤ 100000 * b + 100 ∧
      6000000 ≤ w.qLoU ∧ w.qHiU < 2 ^ 20 * w.qLoU ∧ w.qHiU ≤ 6553600000 ∧
      6000000 ≤ w.rLoU ∧ w.rHiU < 2 ^ 20 * w.rLoU ∧ w.rHiU ≤ 6553600000 ∧
      30100000 ≤ w.sLoU ∧ w.sHiU + 1000 ≤ 2 ^ 20 * (w.sLoU - 1000) ∧
      (∀ d ∈ S_sw.supp,
        (∀ r ∈ coarseWinR N w, Nat.Coprime r d) ∧ (∀ s ∈ coarseWinS N w, Nat.Coprime s d)) := by
    intro w hfd hqL hrL hsL hqH hrH hsH
    have hzU30 : 30000000 ≤ 100000 * zBin * step := by nlinarith
    have hyU30 : 30800000 ≤ 100000 * yBin * step := by nlinarith
    refine ⟨hfd, hqL, hrL, hsL, hqH, hrH, hsH, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, hcop_of_lo w hrL hsL⟩
  dsimp [wins]; unfold buildCoarseFamilyWindows
  dsimp only
  set zU := 100000 * zBin * step
  set yU := 100000 * yBin * step
  set bU := 100000 * b + 100
  set lastQU := if Nat.ble yU (bU - 2 * yU) then yU else bU - 2 * yU
  set span100 := (lastQU - zU) / 100
  set brk1 := zU + 54 * span100
  set brk2 := zU + 80 * span100
  have hzU_le_yU : zU + 800000 ≤ yU := by dsimp [zU, yU]; nlinarith
  have hyU_le_bU : yU ≤ bU := by dsimp [yU, bU]; rw [Nat.mul_assoc]; omega
  have hzU_le_bU : zU + 2 ≤ bU := by omega
  have hlastQU_le : lastQU ≤ bU := by
    dsimp [lastQU]; split_ifs with h
    · exact hyU_le_bU
    · omega
  have hbrk1_le : brk1 ≤ bU := by dsimp [brk1, span100]; omega
  have hbrk2_le : brk2 ≤ bU := by dsimp [brk2, span100]; omega
  have hbrk2_gap : brk2 + 2 ≤ bU := by
    by_cases hle : lastQU ≤ zU
    · have hsp : span100 = 0 := by dsimp [span100]; omega
      dsimp [brk2]; rw [hsp]; omega
    · have hlast_le : lastQU ≤ bU - 2 * yU := by
        dsimp [lastQU]; split_ifs with h
        · exact Nat.ble_eq.mp h
        · exact le_rfl
      have hyU_pos : 2 ≤ yU := by dsimp [yU]; nlinarith
      dsimp [brk2, span100]; omega
  have hbrk1_gap : brk1 + 2 ≤ bU := by dsimp [brk1, brk2] at hbrk2_gap ⊢; omega
  have hmed_len : ([(zU, brk1), (brk1, brk2), (brk2, lastQU)].flatMap fun (lU, rU) =>
      let smallU := (bU - lU) / 2
      let largeU := bU - lU - yU
      ([⟨4, lU, rU, yU, smallU, yU, smallU⟩, ⟨2, lU, rU, yU, smallU, smallU, largeU⟩] : List CoarseWindowU)).length = 6 := rfl
  constructor
  · split_ifs
    · rw [List.length_append, hmed_len]; simp only [List.length_cons, List.length_nil]; omega
    · rw [hmed_len]; decide
  · intro w hw
    have hw_sLe : w.sLoU ≤ w.sHiU := hsLe w hw
    have hmed_case : ∀ lU rU, zU ≤ lU → lU + 2 ≤ bU → rU ≤ bU →
        (w = ⟨4, lU, rU, yU, (bU - lU) / 2, yU, (bU - lU) / 2⟩ ∨
         w = ⟨2, lU, rU, yU, (bU - lU) / 2, (bU - lU) / 2, bU - lU - yU⟩) →
        0 < w.facDen ∧
        zU ≤ w.qLoU ∧ yU ≤ w.rLoU ∧ yU - 1 ≤ w.sLoU ∧
        w.qHiU ≤ bU ∧ w.rHiU ≤ bU ∧ w.sHiU ≤ bU ∧
        6000000 ≤ w.qLoU ∧ w.qHiU < 2 ^ 20 * w.qLoU ∧ w.qHiU ≤ 6553600000 ∧
        6000000 ≤ w.rLoU ∧ w.rHiU < 2 ^ 20 * w.rLoU ∧ w.rHiU ≤ 6553600000 ∧
        30100000 ≤ w.sLoU ∧ w.sHiU + 1000 ≤ 2 ^ 20 * (w.sLoU - 1000) ∧
        (∀ d ∈ S_sw.supp,
          (∀ r ∈ coarseWinR N w, Nat.Coprime r d) ∧ (∀ s ∈ coarseWinS N w, Nat.Coprime s d)) := by
      intro lU rU hlU hlU_gap hrU hor
      rcases hor with rfl | rfl
      · exact hmk ⟨4, lU, rU, yU, (bU - lU) / 2, yU, (bU - lU) / 2⟩ (by dsimp only; decide) hlU le_rfl (by dsimp only; omega) hrU (by dsimp only; omega) (by dsimp only; omega)
      · dsimp only at hw_sLe
        exact hmk ⟨2, lU, rU, yU, (bU - lU) / 2, (bU - lU) / 2, bU - lU - yU⟩ (by dsimp only; decide) hlU le_rfl (by dsimp only; omega) hrU (by dsimp only; omega) (by dsimp only; omega)
    by_cases h3y : Nat.ble (3 * yU + 1) bU = true
    · simp only [h3y, ↓reduceIte, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hw
      have h3y_nat : 3 * yU + 1 ≤ bU := Nat.ble_eq.mp h3y
      rcases hw with ⟨⟨lU, rU⟩, (hpair | hpair | hpair), hmem⟩ | (rfl | rfl)
      · cases hpair; exact hmed_case zU brk1 le_rfl hzU_le_bU hbrk1_le hmem
      · cases hpair; exact hmed_case brk1 brk2 (by omega) hbrk1_gap hbrk2_le hmem
      · cases hpair; exact hmed_case brk2 lastQU (by omega) hbrk2_gap hlastQU_le hmem
      · exact hmk ⟨6, yU, (bU - yU) / 2, yU, (bU - yU) / 2, yU, (bU - yU) / 2⟩ (by dsimp only; decide) (by dsimp only; omega) le_rfl (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
      · exact hmk ⟨2, yU, (bU - yU) / 2, yU, (bU - yU) / 2, (bU - yU) / 2, bU - 2 * yU⟩ (by dsimp only; decide) (by dsimp only; omega) le_rfl (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
    · simp only [h3y, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with ⟨⟨lU, rU⟩, (hpair | hpair | hpair), hmem⟩
      · cases hpair; exact hmed_case zU brk1 le_rfl hzU_le_bU hbrk1_le hmem
      · cases hpair; exact hmed_case brk1 brk2 (by omega) hbrk1_gap hbrk2_le hmem
      · cases hpair; exact hmed_case brk2 lastQU (by omega) hbrk2_gap hlastQU_le hmem

end BuchstabSwitchingK2.FiniteSlabs
