import Mathlib
import Conjectures.Goldbach.GmSmoothedExplicitFormula

-- Apache-2.0. Adapted from the Goldbach community AgocQuatThreeFiveAllspaceOddprimeIffConjecture.

section

-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,3,5,15).
-- Short character sums adapted from goldbach-proofs 7e36bd867,
-- SingleNGeneral2sEnergyGrh (SelbergExplicitCore, SelbergGrhMeanSquare) and
-- alexivy, KcOmegaVeryShortAsymptotic (MinorArcsChar, MinorArcs).

open Complex Real MeasureTheory Set Filter Finset DirichletCharacter
open GoldbachR581 GoldbachR581.Triangular GoldbachZeroCount
open scoped BigOperators

noncomputable section

namespace Q311SingleN2sSelberg

abbrev GRHProp : Prop :=
  ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

def zetaLowZeroFinset : Finset ℂ :=
  (exists_nontrivial_character_zero_finset (1 : DirichletCharacter ℂ 1) 3).choose

lemma mem_zetaLowZeroFinset {s : ℂ} :
    s ∈ zetaLowZeroFinset ↔
      0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ 3 ∧
        (1 : DirichletCharacter ℂ 1).LFunction s = 0 :=
  (exists_nontrivial_character_zero_finset (1 : DirichletCharacter ℂ 1) 3).choose_spec s

def zetaLowZeroConst : ℝ :=
  ((∑ ρ ∈ zetaLowZeroFinset, analyticOrderNatAt (1 : DirichletCharacter ℂ 1).LFunction ρ : ℕ) : ℝ)

lemma zetaLowZeroConst_nonneg : 0 ≤ zetaLowZeroConst := Nat.cast_nonneg _

lemma primitive_unit_zero_count_all {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (t : ℝ) (Z : Finset ℂ)
    (hZ : ∀ z ∈ Z, z.re = 1 / 2 ∧ |z.im - t| ≤ 1 / 2 ∧ χ.LFunction z = 0) :
    ((∑ z ∈ Z, analyticOrderNatAt χ.LFunction z : ℕ) : ℝ) ≤
      zetaLowZeroConst + 5 * Real.log (96 * (q : ℝ) * (|t| + 3)) := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hlog_nn : 0 ≤ Real.log (96 * (q : ℝ) * (|t| + 3)) := by
    apply Real.log_nonneg
    nlinarith [abs_nonneg t]
  by_cases ht : (5 / 2 : ℝ) ≤ |t|
  · have h1 := primitive_window_order_le χ hχ t ht Z (fun z hz => ⟨(hZ z hz).1, (hZ z hz).2.1⟩)
    have hz0 := zetaLowZeroConst_nonneg
    have hnat : ((∑ z ∈ Z, analyticOrderNatAt χ.LFunction z : ℕ) : ℝ) =
        ∑ z ∈ Z, (analyticOrderNatAt χ.LFunction z : ℝ) := by push_cast; rfl
    rw [hnat]
    linarith
  · push_neg at ht
    by_cases h1 : χ = 1
    · subst h1
      have hqeq : q = 1 := by simpa only [DirichletCharacter.conductor_one] using hχ.symm
      subst hqeq
      have hsub : Z ⊆ zetaLowZeroFinset := by
        intro z hz
        obtain ⟨hre, him, hzero⟩ := hZ z hz
        rw [mem_zetaLowZeroFinset]
        refine ⟨by linarith, by linarith, ?_, hzero⟩
        have htri : |z.im| ≤ |z.im - t| + |t| := by
          have := abs_add_le (z.im - t) t
          simpa [sub_add_cancel] using this
        linarith
      have hle : (∑ z ∈ Z, analyticOrderNatAt (1 : DirichletCharacter ℂ 1).LFunction z) ≤
          ∑ z ∈ zetaLowZeroFinset, analyticOrderNatAt (1 : DirichletCharacter ℂ 1).LFunction z :=
        Finset.sum_le_sum_of_subset hsub
      have hleR : ((∑ z ∈ Z, analyticOrderNatAt (1 : DirichletCharacter ℂ 1).LFunction z : ℕ) : ℝ) ≤
          zetaLowZeroConst := by dsimp [zetaLowZeroConst]; exact_mod_cast hle
      linarith
    · have h2 := nonprincipal_window_order_le χ h1 t Z (fun z hz => ⟨(hZ z hz).1, (hZ z hz).2.1⟩)
      have hz0 := zetaLowZeroConst_nonneg
      have hnat : ((∑ z ∈ Z, analyticOrderNatAt χ.LFunction z : ℕ) : ℝ) =
          ∑ z ∈ Z, (analyticOrderNatAt χ.LFunction z : ℝ) := by push_cast; rfl
      rw [hnat]
      linarith

lemma norm_mellin_le_exp {δ : ℝ} (hδ : 0 < δ) {s : ℂ} (hs : s ≠ 0) :
    ‖mellin δ s‖ ≤ Real.exp (δ * |s.re|) := by
  unfold Triangular.mellin
  rw [← Conjectures.Goldbach.GmSmoothingKernelMellin_aux.main_id δ s hδ hs]
  exact Conjectures.Goldbach.GmSmoothingKernelMellin_aux.bound_int δ s hδ

lemma norm_mellin_one_sub_one_le {δ : ℝ} (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    ‖mellin δ 1 - 1‖ ≤ 2 * δ := by
  unfold Triangular.mellin
  rw [← Conjectures.Goldbach.GmSmoothingKernelMellin_aux.main_id δ 1 hδ one_ne_zero]
  have h1 : (1 : ℂ) = ∫ v in (-δ)..δ, (((1 / δ) * (1 - |v| / δ) : ℝ) : ℂ) * 1 := by
    simp only [mul_one, intervalIntegral.integral_ofReal]
    rw [Conjectures.Goldbach.GmSmoothingKernelMellin_aux.integral_ker δ hδ]
    simp
  have hf : Continuous (fun v : ℝ => (((1 / δ) * (1 - |v| / δ) : ℝ) : ℂ) * Complex.exp (1 * (v : ℂ))) := by
    fun_prop
  have hg : Continuous (fun v : ℝ => (((1 / δ) * (1 - |v| / δ) : ℝ) : ℂ) * 1) := by
    fun_prop
  have hsub := (intervalIntegral.integral_sub (μ := volume)
    (hf.intervalIntegrable (-δ) δ) (hg.intervalIntegrable (-δ) δ)).symm
  rw [← h1] at hsub
  rw [hsub]
  calc
    ‖∫ v in (-δ)..δ,
        ((((1 / δ) * (1 - |v| / δ) : ℝ) : ℂ) * Complex.exp (1 * (v : ℂ)) -
         (((1 / δ) * (1 - |v| / δ) : ℝ) : ℂ) * 1)‖
      ≤ ∫ v in (-δ)..δ,
          ‖(((1 / δ) * (1 - |v| / δ) : ℝ) : ℂ) * Complex.exp (1 * (v : ℂ)) -
           (((1 / δ) * (1 - |v| / δ) : ℝ) : ℂ) * 1‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by linarith)
    _ ≤ ∫ v in (-δ)..δ, (1 / δ) * (1 - |v| / δ) * (2 * δ) := by
        refine intervalIntegral.integral_mono_on (by linarith)
          ((continuous_norm.comp (hf.sub hg)).intervalIntegrable _ _)
          ((by fun_prop : Continuous fun v : ℝ => (1 / δ) * (1 - |v| / δ) * (2 * δ)).intervalIntegrable _ _) ?_
        intro v hv
        have habs : |v| ≤ δ := abs_le.mpr ⟨hv.1, hv.2⟩
        have hker : 0 ≤ (1 / δ) * (1 - |v| / δ) :=
          Conjectures.Goldbach.GmSmoothingKernelMellin_aux.ker_nonneg hδ habs
        rw [← mul_sub, one_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hker]
        apply mul_le_mul_of_nonneg_left _ hker
        rw [show Complex.exp (v : ℂ) - 1 = ((Real.exp v - 1 : ℝ) : ℂ) by
          rw [Complex.ofReal_sub, Complex.ofReal_exp, Complex.ofReal_one]]
        rw [Complex.norm_real, Real.norm_eq_abs]
        have hup : Real.exp v - 1 ≤ 2 * δ := by
          have h1e := Real.exp_bound (x := v) (n := 1) (by linarith : |v| ≤ 1) (by omega)
          simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
            pow_one, Nat.factorial_one, mul_one] at h1e
          have h2 : |Real.exp v - 1| ≤ 2 * |v| := by
            have h3 : (2 : ℝ) * |v| = |v| * ((1 + 1) / (1 * 1)) := by ring
            have h4 : |Real.exp v - 1| ≤ |v| * ((1 + 1 : ℕ) / ((1 : ℕ).factorial * (1 : ℕ))) := by
              simpa [sub_eq_add_neg] using h1e
            norm_num at h4
            linarith
          have := le_abs_self (Real.exp v - 1)
          linarith
        have hlo : -(2 * δ) ≤ Real.exp v - 1 := by
          have := Real.add_one_le_exp v
          have := neg_le_of_abs_le habs
          linarith
        exact abs_le.mpr ⟨hlo, hup⟩
    _ = (∫ v in (-δ)..δ, (1 / δ) * (1 - |v| / δ)) * (2 * δ) :=
        intervalIntegral.integral_mul_const _ _
    _ = 2 * δ := by
        rw [Conjectures.Goldbach.GmSmoothingKernelMellin_aux.integral_ker δ hδ, one_mul]

lemma smoothed_diff_explicit_formula (hGRH : GRHProp) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {x h δ T : ℝ} (hx : 4 ≤ x) (hh : 0 < h) (hhx : h ≤ x)
    (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hT : 2 ≤ T) :
    let H := difference (Real.log (x + h)) δ (Real.log x) δ
    ∃ Z : Finset ℂ,
      (∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ T ∧ χ.LFunction s = 0) ∧
      ‖mangoldtSum χ H -
        ((if q = 1 then (h : ℂ) * mellin δ 1 else 0) -
          ∑ ρ ∈ Z, ((analyticOrderNatAt χ.LFunction ρ : ℕ) : ℂ) *
            ((((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) * mellin δ ρ / ρ))‖ ≤
        5 * (Real.log (x + h) + δ - 1 / 8) +
        (8 * Real.sqrt (x + h) * Real.exp (δ / 2) / δ ^ 2) *
          (8 * (Real.log ((q : ℝ) * T) + 6) / T ^ 2) := by
  intro H
  classical
  obtain ⟨Z, hZ⟩ := exists_nontrivial_character_zero_finset χ T
  refine ⟨Z, hZ, ?_⟩
  have hlogx : (1 : ℝ) ≤ Real.log x := by
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 4) hx
    have h4 : (4 : ℝ) = 2 * 2 := by norm_num
    rw [h4, Real.log_mul (by norm_num) (by norm_num)] at h1
    linarith [Real.log_two_gt_d9]
  have hlogxh : Real.log x ≤ Real.log (x + h) :=
    Real.log_le_log (by linarith) (by linarith)
  have ha_le : (1 / 8 : ℝ) ≤ min (Real.log (x + h) - δ) (Real.log x - δ) :=
    le_min (by linarith) (by linarith)
  have hb_le : max (Real.log (x + h) + δ) (Real.log x + δ) ≤ Real.log (x + h) + δ :=
    max_le le_rfl (by linarith)
  have hab : (1 / 8 : ℝ) ≤ Real.log (x + h) + δ := by linarith
  have hcont : Continuous H := continuous_iff_continuousAt.mpr fun t =>
    (difference_hasDerivAt (c := Real.log (x + h)) (c₀ := Real.log x) hδ hδ t).continuousAt
  have hsupp : tsupport H ⊆ Icc (1 / 8 : ℝ) (Real.log (x + h) + δ) :=
    difference_tsupport hδ hδ ha_le hb_le
  have hDecay : HasLaplaceCubicDecay H (1 / 8) (Real.log (x + h) + δ) :=
    laplace_difference_cubic_decay hδ hδ ha_le hb_le
  have hmain := mangoldtSum_eq_full_zero_sums_of_cubic hχ hcont hsupp hab hDecay (by norm_num)

  have hlap : ∀ {z : ℂ}, z ≠ 0 →
      laplaceTransform H z = ((((x + h : ℝ) : ℂ) ^ z - (x : ℂ) ^ z) * mellin δ z) / z := by
    intro z hz
    change laplace (difference (Real.log (x + h)) δ (Real.log x) δ) z = _
    rw [laplace_difference hδ hδ hz]
    have hex1 : Complex.exp ((Real.log (x + h) : ℂ) * z) = ((x + h : ℝ) : ℂ) ^ z := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith)),
        ← Complex.ofReal_log (by linarith)]
    have hex2 : Complex.exp ((Real.log x : ℂ) * z) = (x : ℂ) ^ z := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith)),
        ← Complex.ofReal_log (by linarith)]
    rw [hex1, hex2]; ring
  have hlap1 : laplaceTransform H 1 = (h : ℂ) * mellin δ 1 := by
    rw [hlap one_ne_zero, Complex.cpow_one, Complex.cpow_one, div_one]
    push_cast; ring

  have hdirOrder : ∀ {z : ℂ}, z.re < 1 →
      dirichletOrder χ z = (analyticOrderNatAt χ.LFunction z : ℤ) := by
    intro z hz
    have ha : AnalyticAt ℂ χ.LFunction z := analyticAt_dirichletL_of_regular_parameter (.inl (by
      intro he; norm_num [he] at hz))
    have hm := meromorphicOrderAt_dirichletL_ne_top χ z
    rw [ha.meromorphicOrderAt_eq] at hm
    have hn : analyticOrderAt χ.LFunction z ≠ ⊤ := fun ht => by simp [ht] at hm
    apply WithTop.coe_injective
    rw [dirichletOrder_spec, ha.meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt hn]
    simp
  have hcrit_eq : ∀ z : ℂ, dirichletCriticalZeroTerm χ (laplaceTransform H) z =
      criticalWeighted χ (laplaceTransform H) z := by
    intro z
    by_cases hz : z.re ∈ Ioo (0 : ℝ) 1
    · rcases eq_or_ne (χ.LFunction z) 0 with hzero | hzero
      · simp only [criticalWeighted, hz.1, hz.2, hzero, and_self, ↓reduceIte, dirichletCriticalZeroTerm, hz]
        rw [
          hdirOrder hz.2, Int.cast_natCast]
      · have ha : AnalyticAt ℂ χ.LFunction z := analyticAt_dirichletL_of_regular_parameter (.inl (by
          intro he; have := hz.2; norm_num [he] at this))
        have horder := (ha.analyticOrderAt_eq_zero).2 hzero
        simp [criticalWeighted, hzero, dirichletCriticalZeroTerm, hz, hdirOrder hz.2,
          analyticOrderNatAt, horder]
    · rw [criticalWeighted, if_neg (fun h' => hz ⟨h'.1, h'.2.1⟩), dirichletCriticalZeroTerm, if_neg hz]

  let V (z : ℂ) : ℂ := if z ∈ Z then ((analyticOrderNatAt χ.LFunction z : ℕ) : ℂ) * laplaceTransform H z else 0
  let U (z : ℂ) : ℂ := if T < |z.im| then criticalWeighted χ (laplaceTransform H) z else 0
  let A : ℝ := 8 * Real.sqrt (x + h) * Real.exp (δ / 2) / δ ^ 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hU_spec : ∀ z : ℂ, ‖U z‖ ≠ 0 → z.re = 1 / 2 ∧ T ≤ |z.im| ∧
      ‖U z‖ ≤ A * ((analyticOrderNatAt χ.LFunction z : ℝ) / |z.im| ^ 3) := by
    intro z hz
    have hTz : T < |z.im| := by by_contra h'; exact hz (by simp [U, h'])
    have hRoot : 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0 := by
      by_contra h'; exact hz (by simp [U, hTz, criticalWeighted, h'])
    have hRe : z.re = 1 / 2 := hGRH q χ z hRoot.1 hRoot.2.1 hRoot.2.2
    refine ⟨hRe, hTz.le, ?_⟩
    have hi : 0 < |z.im| := by linarith
    have hzne : z ≠ 0 := fun h' => by simp [h'] at hRoot
    have hnorm_z : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
    have hM : ‖mellin δ z‖ ≤ 4 * Real.exp (δ / 2) / (δ ^ 2 * |z.im| ^ 2) := by
      have h1 := Conjectures.Goldbach.GmSmoothingKernelMellin_aux.bound_closed δ z hδ hzne
      rw [hRe, show |((1 / 2 : ℝ))| = 1 / 2 by norm_num, mul_one_div] at h1
      exact h1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hi.le hnorm_z 2) (by positivity)))
    have hcp1 : ‖((x + h : ℝ) : ℂ) ^ z‖ = Real.sqrt (x + h) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), hRe, Real.sqrt_eq_rpow]
    have hcp2 : ‖(x : ℂ) ^ z‖ = Real.sqrt x := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), hRe, Real.sqrt_eq_rpow]
    have hdiff_cp : ‖((x + h : ℝ) : ℂ) ^ z - (x : ℂ) ^ z‖ ≤ 2 * Real.sqrt (x + h) := by
      calc ‖((x + h : ℝ) : ℂ) ^ z - (x : ℂ) ^ z‖
          ≤ ‖((x + h : ℝ) : ℂ) ^ z‖ + ‖(x : ℂ) ^ z‖ := norm_sub_le _ _
        _ = Real.sqrt (x + h) + Real.sqrt x := by rw [hcp1, hcp2]
        _ ≤ Real.sqrt (x + h) + Real.sqrt (x + h) :=
            by linarith [Real.sqrt_le_sqrt (show x ≤ x + h by linarith)]
        _ = 2 * Real.sqrt (x + h) := by ring
    have hlap_bd : ‖laplaceTransform H z‖ ≤ A / |z.im| ^ 3 := by
      rw [hlap hzne, norm_div, norm_mul]
      calc ‖((x + h : ℝ) : ℂ) ^ z - (x : ℂ) ^ z‖ * ‖mellin δ z‖ / ‖z‖
          ≤ (2 * Real.sqrt (x + h)) * (4 * Real.exp (δ / 2) / (δ ^ 2 * |z.im| ^ 2)) / |z.im| := by
            refine div_le_div₀ (by positivity) (mul_le_mul hdiff_cp hM (norm_nonneg _) (by positivity)) hi hnorm_z
        _ = A / |z.im| ^ 3 := by dsimp [A]; field_simp [hδ.ne', hi.ne']; ring
    dsimp only [U]
    rw [if_pos hTz, criticalWeighted, if_pos hRoot, norm_mul, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left hlap_bd (Nat.cast_nonneg _)).trans_eq (by ring)
  obtain ⟨hUsum, hUbd⟩ := primitive_tsum_tail_norm_bound χ hχ hT hA (fun z => ‖U z‖) (fun _ => norm_nonneg _) hU_spec
  have hVsum : Summable V := summable_of_ne_finset_zero (s := Z) (fun z hz => if_neg hz)
  have hVeq : (∑' z, V z) = ∑ z ∈ Z, ((analyticOrderNatAt χ.LFunction z : ℕ) : ℂ) * laplaceTransform H z := by
    rw [tsum_eq_sum (s := Z) (fun z hz => if_neg hz)]
    exact Finset.sum_congr rfl fun z hz => if_pos hz
  have hsplit : ∀ z : ℂ, dirichletCriticalZeroTerm χ (laplaceTransform H) z = V z + U z := by
    intro z
    rw [hcrit_eq z]
    by_cases hRoot : 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0
    · have hZz : z ∈ Z ↔ |z.im| ≤ T := by simp [hZ, hRoot.1, hRoot.2.1, hRoot.2.2]
      dsimp only [U, V]
      rcases le_or_gt |z.im| T with ht | ht
      · rw [if_pos (hZz.mpr ht), if_neg (not_lt.mpr ht), criticalWeighted, if_pos hRoot, add_zero]
      · rw [if_neg (fun h' => (not_le.mpr ht) (hZz.mp h')), if_pos ht, criticalWeighted, if_pos hRoot, zero_add]
    · have hZz : z ∉ Z := fun hm => by
        have h' := (hZ z).mp hm; exact hRoot ⟨h'.1, h'.2.1, h'.2.2.2⟩
      simp [criticalWeighted, hRoot, U, V, hZz]
  have hcrit : (∑' z, dirichletCriticalZeroTerm χ (laplaceTransform H) z) = (∑' z, V z) + (∑' z, U z) := by
    simp_rw [hsplit]
    exact hVsum.tsum_add hUsum.of_norm
  have hV_final : (∑' z, V z) =
      ∑ ρ ∈ Z, ((analyticOrderNatAt χ.LFunction ρ : ℕ) : ℂ) *
        ((((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) * mellin δ ρ / ρ) := by
    rw [hVeq]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have hρne : ρ ≠ 0 := fun h' => by have := ((hZ ρ).mp hρ).1; simp [h'] at this
    rw [hlap hρne]

  have htriv : ‖∑' n, laplaceTransform H (dirichletTrivialZero χ n)‖ ≤
      5 * (Real.log (x + h) + δ - 1 / 8) := by
    change ‖∑' n, laplace H (dirichletTrivialZero χ n)‖ ≤ _
    refine norm_laplace_tsum_of_negative_real_parts hab hcont hsupp (norm_difference_le_one hδ hδ)
      (dirichletTrivialZero χ) ?_
    intro n
    rw [dirichletTrivialZero]
    split_ifs <;> simp [Complex.mul_re] <;> linarith
  have hif1 : (if q = 1 then laplaceTransform H 1 else 0) = if q = 1 then (h : ℂ) * mellin δ 1 else 0 := by
    split_ifs <;> simp [hlap1]
  rw [hmain, hcrit, hV_final, hif1]
  have halg :
      ((if q = 1 then (h : ℂ) * mellin δ 1 else 0) -
        ∑' n, laplaceTransform H (dirichletTrivialZero χ n) -
        ((∑ ρ ∈ Z, ((analyticOrderNatAt χ.LFunction ρ : ℕ) : ℂ) *
            ((((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) * mellin δ ρ / ρ)) + ∑' z, U z)) -
      ((if q = 1 then (h : ℂ) * mellin δ 1 else 0) -
        ∑ ρ ∈ Z, ((analyticOrderNatAt χ.LFunction ρ : ℕ) : ℂ) *
          ((((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) * mellin δ ρ / ρ)) =
      -(∑' n, laplaceTransform H (dirichletTrivialZero χ n)) + -(∑' z, U z) := by ring
  rw [halg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, norm_neg]
  exact add_le_add htriv ((norm_tsum_le_tsum_norm hUsum).trans hUbd)

lemma norm_mangoldtSum_diff_sub_sharp_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {X x h δ : ℝ} (hX : 10 ≤ X) (hx : 4 ≤ x) (hh : 0 < h) (hxh : x + h ≤ 3 * X)
    (hδ : δ = 1 / (100 * X)) :
    let H := difference (Real.log (x + h)) δ (Real.log x) δ
    let Nmax := ⌊4 * X⌋₊
    ‖mangoldtSum χ H -
      ∑ n ∈ Finset.Icc 1 Nmax,
        if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) else 0‖ ≤
      6 * Real.log (4 * X) := by
  intro H Nmax
  have hδpos : 0 < δ := by rw [hδ]; positivity
  have hδ4 : δ ≤ 1 / 4 := by rw [hδ]; rw [div_le_iff₀ (by positivity)]; linarith
  have hexp_hi : Real.exp δ * (x + h) ≤ 4 * X := by
    have h1 : Real.exp δ ≤ 1 + 2 * δ := by
      have h2 := Real.exp_bound (x := δ) (n := 1) (by rw [abs_of_pos hδpos]; linarith) (by omega)
      simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
        pow_one, Nat.factorial_one, mul_one] at h2
      have h3 : Real.exp δ - 1 ≤ |Real.exp δ - 1| := le_abs_self _
      norm_num at h2
      rw [abs_of_pos hδpos] at h2
      linarith
    have h2 : (1 + 2 * δ) * (x + h) ≤ 4 * X := by
      have : 2 * δ * (x + h) ≤ 1 := by
        rw [hδ]; field_simp [show X ≠ 0 by linarith]; linarith
      nlinarith
    exact (mul_le_mul_of_nonneg_right h1 (by linarith)).trans h2
  have hmang_fin : mangoldtSum χ H =
      ∑ n ∈ Finset.Icc 1 Nmax,
        (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) * (H (Real.log (n : ℝ)) : ℂ) := by
    unfold mangoldtSum
    rw [tsum_eq_sum (s := Finset.Icc 1 Nmax)]
    intro n hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hgt : Nmax < n := by
        by_contra hle; exact hn (Finset.mem_Icc.mpr ⟨by omega, not_lt.mp hle⟩)
      have hn_gt : 4 * X < (n : ℝ) := (Nat.floor_lt (by positivity)).mp hgt
      have h1 : Real.exp δ * (x + h) < (n : ℝ) := lt_of_le_of_lt hexp_hi hn_gt
      have h2 : δ ≤ Real.log (n : ℝ) - Real.log (x + h) := by
        rw [← Real.log_div (by positivity) (by linarith), ← Real.log_exp δ]
        exact Real.log_le_log (Real.exp_pos _) ((le_div_iff₀ (by linarith)).mpr h1.le)
      have h3 : δ ≤ Real.log (n : ℝ) - Real.log x := by
        have := Real.log_le_log (by linarith) (show x ≤ x + h by linarith)
        linarith
      have hH0 : H (Real.log (n : ℝ)) = 0 := by
        dsimp only [H, difference]
        rw [window_eq_zero hδpos h2, window_eq_zero hδpos h3, sub_self]
      rw [hH0, Complex.ofReal_zero, mul_zero]
  rw [hmang_fin, ← Finset.sum_sub_distrib]

  let B := (Finset.Icc 1 Nmax).filter (fun n : ℕ =>
    (Real.exp (-δ) * x < (n : ℝ) ∧ (n : ℝ) < Real.exp δ * x) ∨
    (Real.exp (-δ) * (x + h) < (n : ℝ) ∧ (n : ℝ) < Real.exp δ * (x + h)))
  have hzero_off : ∀ n ∈ Finset.Icc 1 Nmax, n ∉ B →
      (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) * (H (Real.log (n : ℝ)) : ℂ) -
        (if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) else 0) = 0 := by
    intro n hn hnB
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hnot : ¬ ((Real.exp (-δ) * x < (n : ℝ) ∧ (n : ℝ) < Real.exp δ * x) ∨
        (Real.exp (-δ) * (x + h) < (n : ℝ) ∧ (n : ℝ) < Real.exp δ * (x + h))) := by
      intro h'; exact hnB (Finset.mem_filter.mpr ⟨hn, h'⟩)
    have hnx : (n : ℝ) ≤ Real.exp (-δ) * x ∨ Real.exp δ * x ≤ (n : ℝ) := by
      by_contra hc; push_neg at hc; exact hnot (Or.inl hc)
    have hnxh : (n : ℝ) ≤ Real.exp (-δ) * (x + h) ∨ Real.exp δ * (x + h) ≤ (n : ℝ) := by
      by_contra hc; push_neg at hc; exact hnot (Or.inr hc)
    have hex_lt1 : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hex_gt1 : 1 < Real.exp δ := Real.one_lt_exp_iff.mpr hδpos
    rcases hnx with hlo_x | hhi_x
    ·
      have hlt_x : (n : ℝ) < x := lt_of_le_of_lt hlo_x (by nlinarith)
      have hlog1 : Real.log (n : ℝ) - Real.log x ≤ -δ := by
        rw [← Real.log_div (by positivity) (by linarith), ← Real.log_exp (-δ)]
        exact Real.log_le_log (by positivity) ((div_le_iff₀ (by linarith)).mpr hlo_x)
      have hlog2 : Real.log (n : ℝ) - Real.log (x + h) ≤ -δ := by
        have := Real.log_le_log (by linarith) (show x ≤ x + h by linarith); linarith
      have hH0 : H (Real.log (n : ℝ)) = 0 := by
        dsimp only [H, difference]; rw [window_eq_one hlog2, window_eq_one hlog1, sub_self]
      rw [hH0, if_neg (by intro hc; linarith [hc.1])]; simp
    · rcases hnxh with hlo_xh | hhi_xh
      ·
        have hgt_x : x < (n : ℝ) := lt_of_lt_of_le (by nlinarith) hhi_x
        have hle_xh : (n : ℝ) ≤ x + h := hlo_xh.trans (by nlinarith)
        have hlog1 : δ ≤ Real.log (n : ℝ) - Real.log x := by
          rw [← Real.log_div (by positivity) (by linarith), ← Real.log_exp δ]
          exact Real.log_le_log (Real.exp_pos _) ((le_div_iff₀ (by linarith)).mpr hhi_x)
        have hlog2 : Real.log (n : ℝ) - Real.log (x + h) ≤ -δ := by
          rw [← Real.log_div (by positivity) (by linarith), ← Real.log_exp (-δ)]
          exact Real.log_le_log (by positivity) ((div_le_iff₀ (by linarith)).mpr hlo_xh)
        have hH1 : H (Real.log (n : ℝ)) = 1 := by
          dsimp only [H, difference]; rw [window_eq_one hlog2, window_eq_zero hδpos hlog1, sub_zero]
        rw [hH1, if_pos ⟨hgt_x, hle_xh⟩]; simp
      ·
        have hgt_xh : x + h < (n : ℝ) := lt_of_lt_of_le (by nlinarith) hhi_xh
        have hlog1 : δ ≤ Real.log (n : ℝ) - Real.log x := by
          rw [← Real.log_div (by positivity) (by linarith), ← Real.log_exp δ]
          exact Real.log_le_log (Real.exp_pos _) ((le_div_iff₀ (by linarith)).mpr hhi_x)
        have hlog2 : δ ≤ Real.log (n : ℝ) - Real.log (x + h) := by
          rw [← Real.log_div (by positivity) (by linarith), ← Real.log_exp δ]
          exact Real.log_le_log (Real.exp_pos _) ((le_div_iff₀ (by linarith)).mpr hhi_xh)
        have hH0 : H (Real.log (n : ℝ)) = 0 := by
          dsimp only [H, difference]; rw [window_eq_zero hδpos hlog2, window_eq_zero hδpos hlog1, sub_self]
        rw [hH0, if_neg (by intro hc; linarith [hc.2])]; simp
  rw [← Finset.sum_subset (Finset.filter_subset _ _) hzero_off]

  have hinterval_card : ∀ y : ℝ, 0 < y → y ≤ 3 * X →
      ((Finset.Icc 1 Nmax).filter (fun n : ℕ =>
        Real.exp (-δ) * y < (n : ℝ) ∧ (n : ℝ) < Real.exp δ * y)).card ≤ 1 := by
    intro y hy hyX
    have hgap : Real.exp δ * y - Real.exp (-δ) * y < 1 := by
      have he1 : Real.exp δ ≤ 1 + 2 * δ := by
        have h2 := Real.exp_bound (x := δ) (n := 1) (by rw [abs_of_pos hδpos]; linarith) (by omega)
        simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
          pow_one, Nat.factorial_one, mul_one] at h2
        have h3 : Real.exp δ - 1 ≤ |Real.exp δ - 1| := le_abs_self _
        norm_num at h2; rw [abs_of_pos hδpos] at h2; linarith
      have he2 : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
      have hdiff : Real.exp δ - Real.exp (-δ) ≤ 3 * δ := by linarith
      calc Real.exp δ * y - Real.exp (-δ) * y
          = (Real.exp δ - Real.exp (-δ)) * y := by ring
        _ ≤ (3 * δ) * (3 * X) := mul_le_mul hdiff hyX hy.le (by positivity)
        _ = 9 / 100 := by rw [hδ]; field_simp [show X ≠ 0 by linarith]; ring
        _ < 1 := by norm_num
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    have hab1 : (a : ℝ) - (b : ℝ) < 1 := by linarith
    have hab2 : (b : ℝ) - (a : ℝ) < 1 := by linarith
    have hle1 : a ≤ b := by
      by_contra hlt; have : b + 1 ≤ a := by omega
      have : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast this
      linarith
    have hle2 : b ≤ a := by
      by_contra hlt; have : a + 1 ≤ b := by omega
      have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast this
      linarith
    omega
  have hB_card : B.card ≤ 2 := by
    let B1 := (Finset.Icc 1 Nmax).filter (fun n : ℕ => Real.exp (-δ) * x < (n : ℝ) ∧ (n : ℝ) < Real.exp δ * x)
    let B2 := (Finset.Icc 1 Nmax).filter (fun n : ℕ => Real.exp (-δ) * (x + h) < (n : ℝ) ∧ (n : ℝ) < Real.exp δ * (x + h))
    have hsub : B ⊆ B1 ∪ B2 := by
      intro n hn
      rcases (Finset.mem_filter.mp hn).2 with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, h2⟩)
    calc B.card ≤ (B1 ∪ B2).card := Finset.card_le_card hsub
      _ ≤ B1.card + B2.card := Finset.card_union_le _ _
      _ ≤ 1 + 1 := Nat.add_le_add (hinterval_card x (by linarith) (by linarith)) (hinterval_card (x + h) (by linarith) hxh)
      _ = 2 := rfl
  calc
    ‖∑ n ∈ B, ((χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) * (H (Real.log (n : ℝ)) : ℂ) -
        if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) else 0)‖
      ≤ ∑ n ∈ B, ‖(χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) * (H (Real.log (n : ℝ)) : ℂ) -
          if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) else 0‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _n ∈ B, (2 * Real.log (4 * X)) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
        have hΛ_le : ArithmeticFunction.vonMangoldt n ≤ Real.log (4 * X) := by
          refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
          apply Real.log_le_log (by exact_mod_cast hnI.1)
          exact (Nat.cast_le.mpr hnI.2).trans (Nat.floor_le (by positivity))
        have hχ_le : ‖χ (n : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
        have hH_le : ‖(H (Real.log (n : ℝ)) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real]; exact norm_difference_le_one hδpos hδpos _
        have hterm1 : ‖(χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) * (H (Real.log (n : ℝ)) : ℂ)‖ ≤
            Real.log (4 * X) := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          calc ‖χ (n : ZMod q)‖ * ArithmeticFunction.vonMangoldt n * ‖(H (Real.log (n : ℝ)) : ℂ)‖
              ≤ 1 * Real.log (4 * X) * 1 := by
                have h1 := mul_le_mul hχ_le hΛ_le ArithmeticFunction.vonMangoldt_nonneg zero_le_one
                exact mul_le_mul h1 hH_le (norm_nonneg _) (mul_nonneg zero_le_one (Real.log_nonneg (by linarith)))
            _ = Real.log (4 * X) := by ring
        have hterm2 : ‖if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then
              χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) else 0‖ ≤ Real.log (4 * X) := by
          split_ifs
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            calc ‖χ (n : ZMod q)‖ * ArithmeticFunction.vonMangoldt n
                ≤ 1 * Real.log (4 * X) := mul_le_mul hχ_le hΛ_le ArithmeticFunction.vonMangoldt_nonneg zero_le_one
              _ = Real.log (4 * X) := one_mul _
          · rw [norm_zero]; exact Real.log_nonneg (by linarith)
        exact (norm_sub_le _ _).trans (by linarith)
    _ = (B.card : ℝ) * (2 * Real.log (4 * X)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * (2 * Real.log (4 * X)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hB_card) (mul_nonneg zero_le_two (Real.log_nonneg (by linarith)))
    _ ≤ 6 * Real.log (4 * X) := by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 4 * X by linarith)]

lemma gaussian_exp_sum_L2_bound (Z : Finset ℂ) (c : ℂ → ℂ) (a b : ℝ) (hab : a ≤ b) (hlen : b - a ≤ 4) :
    ∫ u in a..b, ‖∑ ρ ∈ Z, c ρ * Complex.exp (((ρ.im * u : ℝ) : ℂ) * Complex.I)‖ ^ 2 ≤
      500 * ∑ k ∈ Z.image (fun ρ => ⌊ρ.im⌋),
        (∑ ρ ∈ Z.filter (fun ρ => ⌊ρ.im⌋ = k), ‖c ρ‖) ^ 2 := by
  let u₀ : ℝ := (a + b) / 2
  let f (u : ℝ) : ℂ := ∑ ρ ∈ Z, c ρ * Complex.exp (((ρ.im * u : ℝ) : ℂ) * Complex.I)
  have hf_cont : Continuous f := by dsimp [f]; fun_prop

  have hdom : ∀ u ∈ Set.Icc a b,
      ‖f u‖ ^ 2 ≤ Real.exp 2 * (Real.exp (-((u - u₀) ^ 2 / 2)) * ‖f u‖ ^ 2) := by
    intro u hu
    have hdu : |u - u₀| ≤ 2 := by
      rw [abs_le]; dsimp only [u₀]; constructor <;> linarith [hu.1, hu.2]
    have hsq : (u - u₀) ^ 2 / 2 ≤ 2 := by
      have : (u - u₀) ^ 2 ≤ 4 := by
        have := sq_le_sq.mpr (show |u - u₀| ≤ |(2 : ℝ)| by simpa using hdu)
        norm_num at this; exact this
      linarith
    have h1 : 1 ≤ Real.exp 2 * Real.exp (-((u - u₀) ^ 2 / 2)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    calc ‖f u‖ ^ 2 = 1 * ‖f u‖ ^ 2 := (one_mul _).symm
      _ ≤ (Real.exp 2 * Real.exp (-((u - u₀) ^ 2 / 2))) * ‖f u‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = _ := by ring

  have hgauss_term : ∀ (γ : ℝ),
      ∫ u : ℝ, Complex.exp (((γ * u : ℝ) : ℂ) * Complex.I) *
        ((Real.exp (-((u - u₀) ^ 2 / 2)) : ℝ) : ℂ) =
      Complex.exp (((γ * u₀ : ℝ) : ℂ) * Complex.I) *
        (((Real.sqrt (2 * Real.pi) * Real.exp (-(γ ^ 2 / 2)) : ℝ) : ℂ)) := by
    intro γ
    have hshift :
        (∫ u : ℝ, Complex.exp (((γ * u : ℝ) : ℂ) * Complex.I) *
          ((Real.exp (-((u - u₀) ^ 2 / 2)) : ℝ) : ℂ)) =
        ∫ v : ℝ, Complex.exp (((γ * (v + u₀) : ℝ) : ℂ) * Complex.I) *
          ((Real.exp (-(v ^ 2 / 2)) : ℝ) : ℂ) := by
      have h0 := MeasureTheory.integral_add_right_eq_self (μ := volume)
        (fun u : ℝ => Complex.exp (((γ * u : ℝ) : ℂ) * Complex.I) *
          ((Real.exp (-((u - u₀) ^ 2 / 2)) : ℝ) : ℂ)) u₀
      simp only [add_sub_cancel_right] at h0
      exact h0.symm
    rw [hshift]
    have hfactor : ∀ v : ℝ,
        Complex.exp (((γ * (v + u₀) : ℝ) : ℂ) * Complex.I) * ((Real.exp (-(v ^ 2 / 2)) : ℝ) : ℂ) =
        Complex.exp (((γ * u₀ : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (Complex.I * (γ : ℂ) * (v : ℂ)) * Complex.exp (-((1 / 2 : ℂ)) * (v : ℂ) ^ 2)) := by
      intro v
      have h1 : Complex.exp (((γ * (v + u₀) : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((γ * u₀ : ℝ) : ℂ) * Complex.I) * Complex.exp (Complex.I * (γ : ℂ) * (v : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have h2 : ((Real.exp (-(v ^ 2 / 2)) : ℝ) : ℂ) = Complex.exp (-((1 / 2 : ℂ)) * (v : ℂ) ^ 2) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      rw [h1, h2, mul_assoc]
    simp_rw [hfactor]
    rw [MeasureTheory.integral_const_mul]
    have hb : (0 : ℝ) < ((1 / 2 : ℂ)).re := by norm_num
    have hfg := fourierIntegral_gaussian hb (γ : ℂ)
    rw [hfg]
    congr 1
    have h1 : ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ ((1 : ℂ) / 2) = (Real.sqrt (2 * Real.pi) : ℂ) := by
      symm
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
      congr 1
      · push_cast; ring
      · push_cast; ring
    have h2 : Complex.exp (-(γ : ℂ) ^ 2 / (4 * (1 / 2 : ℂ))) = (Real.exp (-(γ ^ 2 / 2)) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [h1, h2, Complex.ofReal_mul]
  have hint_pair : ∀ (ρ₁ ρ₂ : ℂ),
      Integrable (fun u : ℝ =>
        (c ρ₁ * starRingEnd ℂ (c ρ₂)) *
          (Complex.exp ((((ρ₁.im - ρ₂.im) * u : ℝ) : ℂ) * Complex.I) *
            ((Real.exp (-((u - u₀) ^ 2 / 2)) : ℝ) : ℂ))) := by
    intro ρ₁ ρ₂
    have hreal_int : Integrable (fun u : ℝ => ‖c ρ₁ * starRingEnd ℂ (c ρ₂)‖ * Real.exp (-((u - u₀) ^ 2 / 2))) := by
      have h0 : Integrable (fun v : ℝ => Real.exp (-(1 / 2 : ℝ) * v ^ 2)) := integrable_exp_neg_mul_sq (by norm_num)
      have h1 : Integrable (fun u : ℝ => Real.exp (-((u - u₀) ^ 2 / 2))) := by
        simpa [div_eq_mul_inv, mul_comm, neg_mul] using h0.comp_sub_right u₀
      exact h1.const_mul _
    refine hreal_int.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun u => ?_)
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, le_refl]
  have hint_fn : Integrable (fun u : ℝ => Real.exp (-((u - u₀) ^ 2 / 2)) * ‖f u‖ ^ 2) := by
    have hbound_f : ∃ M : ℝ, ∀ u : ℝ, ‖f u‖ ^ 2 ≤ M := by
      refine ⟨(∑ ρ ∈ Z, ‖c ρ‖) ^ 2, fun u => ?_⟩
      have h1 : ‖f u‖ ≤ ∑ ρ ∈ Z, ‖c ρ‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ _ => ?_)
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    obtain ⟨M, hM⟩ := hbound_f
    have h0 : Integrable (fun u : ℝ => Real.exp (-((u - u₀) ^ 2 / 2)) * M) := by
      have hbase : Integrable (fun v : ℝ => Real.exp (-(1 / 2 : ℝ) * v ^ 2)) := integrable_exp_neg_mul_sq (by norm_num)
      have h1 : Integrable (fun u : ℝ => Real.exp (-((u - u₀) ^ 2 / 2))) := by
        simpa [div_eq_mul_inv, mul_comm, neg_mul] using hbase.comp_sub_right u₀
      exact h1.mul_const M
    refine h0.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hM u) (Real.exp_pos _).le
  have hstep1 :
      ∫ u in a..b, ‖f u‖ ^ 2 ≤ Real.exp 2 * ∫ u : ℝ, Real.exp (-((u - u₀) ^ 2 / 2)) * ‖f u‖ ^ 2 := by
    calc ∫ u in a..b, ‖f u‖ ^ 2
        ≤ ∫ u in a..b, Real.exp 2 * (Real.exp (-((u - u₀) ^ 2 / 2)) * ‖f u‖ ^ 2) :=
          intervalIntegral.integral_mono_on hab
            ((continuous_norm.comp hf_cont |>.pow 2).intervalIntegrable a b)
            ((continuous_const.mul ((by fun_prop : Continuous fun u : ℝ => Real.exp (-((u - u₀) ^ 2 / 2))).mul
              (continuous_norm.comp hf_cont |>.pow 2))).intervalIntegrable a b)
            hdom
      _ = Real.exp 2 * ∫ u in a..b, Real.exp (-((u - u₀) ^ 2 / 2)) * ‖f u‖ ^ 2 :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ Real.exp 2 * ∫ u : ℝ, Real.exp (-((u - u₀) ^ 2 / 2)) * ‖f u‖ ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          rw [intervalIntegral.integral_of_le hab]
          exact setIntegral_le_integral hint_fn (Filter.Eventually.of_forall fun u => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))

  have hnorm_sq_eq : ∀ u : ℝ,
      ((Real.exp (-((u - u₀) ^ 2 / 2)) * ‖f u‖ ^ 2 : ℝ) : ℂ) =
      ∑ ρ₁ ∈ Z, ∑ ρ₂ ∈ Z,
        (c ρ₁ * starRingEnd ℂ (c ρ₂)) *
          (Complex.exp ((((ρ₁.im - ρ₂.im) * u : ℝ) : ℂ) * Complex.I) *
            ((Real.exp (-((u - u₀) ^ 2 / 2)) : ℝ) : ℂ)) := by
    intro u
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj', mul_comm (Real.exp _ : ℂ)]
    dsimp only [f]
    rw [map_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ρ₁ _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ρ₂ _ => ?_
    rw [map_mul, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    have hex : Complex.exp (((ρ₁.im * u : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((ρ₂.im * u : ℝ) : ℂ) * -Complex.I) =
        Complex.exp ((((ρ₁.im - ρ₂.im) * u : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc c ρ₁ * Complex.exp (((ρ₁.im * u : ℝ) : ℂ) * Complex.I) *
          ((starRingEnd ℂ) (c ρ₂) * Complex.exp (((ρ₂.im * u : ℝ) : ℂ) * -Complex.I)) *
          ((Real.exp (-((u - u₀) ^ 2 / 2)) : ℝ) : ℂ)
        = (c ρ₁ * (starRingEnd ℂ) (c ρ₂)) *
            ((Complex.exp (((ρ₁.im * u : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((ρ₂.im * u : ℝ) : ℂ) * -Complex.I)) *
              ((Real.exp (-((u - u₀) ^ 2 / 2)) : ℝ) : ℂ)) := by ring
      _ = _ := by rw [hex]
  have hint_full :
      ∫ u : ℝ, Real.exp (-((u - u₀) ^ 2 / 2)) * ‖f u‖ ^ 2 ≤
        Real.sqrt (2 * Real.pi) *
          ∑ ρ₁ ∈ Z, ∑ ρ₂ ∈ Z, ‖c ρ₁‖ * ‖c ρ₂‖ * Real.exp (-((ρ₁.im - ρ₂.im) ^ 2 / 2)) := by
    have hnn : 0 ≤ ∫ u : ℝ, Real.exp (-((u - u₀) ^ 2 / 2)) * ‖f u‖ ^ 2 :=
      integral_nonneg fun u => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    have hceq :
        (((∫ u : ℝ, Real.exp (-((u - u₀) ^ 2 / 2)) * ‖f u‖ ^ 2 : ℝ) : ℂ)) =
        ∑ ρ₁ ∈ Z, ∑ ρ₂ ∈ Z,
          (c ρ₁ * starRingEnd ℂ (c ρ₂)) *
            (Complex.exp ((((ρ₁.im - ρ₂.im) * u₀ : ℝ) : ℂ) * Complex.I) *
              (((Real.sqrt (2 * Real.pi) * Real.exp (-((ρ₁.im - ρ₂.im) ^ 2 / 2)) : ℝ) : ℂ))) := by
      have hint_sum : ∀ (S : Finset ℂ) (g : ℂ → ℝ → ℂ), (∀ z ∈ S, Integrable (g z)) →
          Integrable (fun u : ℝ => ∑ z ∈ S, g z u) ∧
          (∫ u : ℝ, ∑ z ∈ S, g z u) = ∑ z ∈ S, ∫ u : ℝ, g z u := by
        intro S g hg
        classical
        induction S using Finset.induction_on with
        | empty => simp [integrable_zero]
        | insert z S hz ih =>
          obtain ⟨hi, heq⟩ := ih fun w hw => hg w (Finset.mem_insert_of_mem hw)
          have hz_int := hg z (Finset.mem_insert_self z S)
          simp_rw [Finset.sum_insert hz]
          exact ⟨hz_int.add hi, by rw [MeasureTheory.integral_add hz_int hi, heq]⟩
      have hof : (((∫ u : ℝ, Real.exp (-((u - u₀) ^ 2 / 2)) * ‖f u‖ ^ 2 : ℝ) : ℂ)) =
          ∫ u : ℝ, ((Real.exp (-((u - u₀) ^ 2 / 2)) * ‖f u‖ ^ 2 : ℝ) : ℂ) :=
        (integral_ofReal (f := fun u : ℝ => Real.exp (-((u - u₀) ^ 2 / 2)) * ‖f u‖ ^ 2)).symm
      rw [hof]
      simp_rw [hnorm_sq_eq]
      rw [(hint_sum Z _ fun ρ₁ _ => (hint_sum Z _ fun ρ₂ _ => hint_pair ρ₁ ρ₂).1).2]
      refine Finset.sum_congr rfl fun ρ₁ _ => ?_
      rw [(hint_sum Z _ fun ρ₂ _ => hint_pair ρ₁ ρ₂).2]
      refine Finset.sum_congr rfl fun ρ₂ _ => ?_
      rw [integral_const_mul, hgauss_term (ρ₁.im - ρ₂.im)]
    calc ∫ u : ℝ, Real.exp (-((u - u₀) ^ 2 / 2)) * ‖f u‖ ^ 2
        = ‖(((∫ u : ℝ, Real.exp (-((u - u₀) ^ 2 / 2)) * ‖f u‖ ^ 2 : ℝ) : ℂ))‖ := by
            rw [Complex.norm_real, Real.norm_of_nonneg hnn]
      _ ≤ ∑ ρ₁ ∈ Z, ∑ ρ₂ ∈ Z,
            ‖(c ρ₁ * starRingEnd ℂ (c ρ₂)) *
              (Complex.exp ((((ρ₁.im - ρ₂.im) * u₀ : ℝ) : ℂ) * Complex.I) *
                (((Real.sqrt (2 * Real.pi) * Real.exp (-((ρ₁.im - ρ₂.im) ^ 2 / 2)) : ℝ) : ℂ)))‖ := by
            rw [hceq]
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ₁ _ => norm_sum_le _ _)
      _ = Real.sqrt (2 * Real.pi) *
            ∑ ρ₁ ∈ Z, ∑ ρ₂ ∈ Z, ‖c ρ₁‖ * ‖c ρ₂‖ * Real.exp (-((ρ₁.im - ρ₂.im) ^ 2 / 2)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ρ₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ρ₂ _ => ?_
            rw [norm_mul, norm_mul, norm_mul, starRingEnd_apply, norm_star,
              Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
              Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)]
            ring

  let K := Z.image (fun ρ => ⌊ρ.im⌋)
  let A (k : ℤ) : ℝ := ∑ ρ ∈ Z.filter (fun ρ => ⌊ρ.im⌋ = k), ‖c ρ‖
  have hA_nn : ∀ k, 0 ≤ A k := fun k => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hdecay_bin : ∀ ρ₁ ∈ Z, ∀ ρ₂ ∈ Z,
      Real.exp (-((ρ₁.im - ρ₂.im) ^ 2 / 2)) ≤
        Real.exp 1 * Real.exp (-((((⌊ρ₁.im⌋ - ⌊ρ₂.im⌋ : ℤ) : ℝ)) ^ 2 / 4)) := by
    intro ρ₁ _ ρ₂ _
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1a : ((⌊ρ₁.im⌋ : ℤ) : ℝ) ≤ ρ₁.im := Int.floor_le _
    have h1b : ρ₁.im < ((⌊ρ₁.im⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
    have h2a : ((⌊ρ₂.im⌋ : ℤ) : ℝ) ≤ ρ₂.im := Int.floor_le _
    have h2b : ρ₂.im < ((⌊ρ₂.im⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
    set d : ℝ := (⌊ρ₁.im⌋ : ℝ) - (⌊ρ₂.im⌋ : ℝ)
    set e : ℝ := (ρ₁.im - (⌊ρ₁.im⌋ : ℝ)) - (ρ₂.im - (⌊ρ₂.im⌋ : ℝ))
    have he : |e| ≤ 1 := abs_le.mpr ⟨by dsimp only [e]; linarith only [h1a, h1b, h2a, h2b],
      by dsimp only [e]; linarith only [h1a, h1b, h2a, h2b]⟩
    have he2 : e ^ 2 ≤ 1 := by nlinarith only [abs_le.mp he]
    have hde : ρ₁.im - ρ₂.im = d + e := by dsimp only [d, e]; ring
    have hcast : ((⌊ρ₁.im⌋ - ⌊ρ₂.im⌋ : ℤ) : ℝ) = d := by push_cast; rfl
    rw [hde, hcast]
    nlinarith only [sq_nonneg (d + 2 * e), he2]
  have hbin_sum :
      ∑ ρ₁ ∈ Z, ∑ ρ₂ ∈ Z, ‖c ρ₁‖ * ‖c ρ₂‖ * Real.exp (-((ρ₁.im - ρ₂.im) ^ 2 / 2)) ≤
        Real.exp 1 * ∑ k₁ ∈ K, ∑ k₂ ∈ K, A k₁ * A k₂ * Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4)) := by
    have h1 :
        ∑ ρ₁ ∈ Z, ∑ ρ₂ ∈ Z, ‖c ρ₁‖ * ‖c ρ₂‖ * Real.exp (-((ρ₁.im - ρ₂.im) ^ 2 / 2)) ≤
        Real.exp 1 * ∑ ρ₁ ∈ Z, ∑ ρ₂ ∈ Z,
          ‖c ρ₁‖ * ‖c ρ₂‖ * Real.exp (-(((⌊ρ₁.im⌋ - ⌊ρ₂.im⌋ : ℤ) : ℝ) ^ 2 / 4)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ρ₁ hρ₁ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ρ₂ hρ₂ => ?_
      exact (mul_le_mul_of_nonneg_left (hdecay_bin ρ₁ hρ₁ ρ₂ hρ₂) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)
    refine h1.trans_eq ?_
    congr 1
    have hfiber : ∀ g : ℂ → ℝ,
        ∑ ρ ∈ Z, g ρ = ∑ k ∈ K, ∑ ρ ∈ Z.filter (fun ρ => ⌊ρ.im⌋ = k), g ρ := fun g =>
      (Finset.sum_fiberwise_of_maps_to (fun ρ hρ => Finset.mem_image_of_mem _ hρ) g).symm
    rw [hfiber]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    have hinner : ∀ ρ₁ ∈ Z.filter (fun ρ => ⌊ρ.im⌋ = k₁),
        (∑ ρ₂ ∈ Z, ‖c ρ₁‖ * ‖c ρ₂‖ * Real.exp (-(((⌊ρ₁.im⌋ - ⌊ρ₂.im⌋ : ℤ) : ℝ) ^ 2 / 4))) =
        ∑ k₂ ∈ K, ‖c ρ₁‖ * A k₂ * Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4)) := by
      intro ρ₁ hρ₁
      have hk1 : ⌊ρ₁.im⌋ = k₁ := (Finset.mem_filter.mp hρ₁).2
      rw [hfiber]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      dsimp only [A]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ρ₂ hρ₂ => ?_
      have hk2 : ⌊ρ₂.im⌋ = k₂ := (Finset.mem_filter.mp hρ₂).2
      rw [hk1, hk2]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    dsimp only [A]
    simp_rw [← Finset.sum_mul]

  have hrow_exp : ∀ k₁ : ℤ, ∑ k₂ ∈ K, Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4)) ≤ 9 := by
    intro k₁
    let K_nonneg := (K.image (fun k₂ => (k₁ - k₂).natAbs))

    have hexp_geom : ∀ m : ℕ, Real.exp (-((m : ℝ) ^ 2 / 4)) ≤ (4 / 5 : ℝ) ^ m := by
      intro m
      rcases m with _ | _ | m'
      · simp
      · norm_num
        have h1 : Real.exp (-(1 / 4 : ℝ)) ≤ 4 / 5 := by
          rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
          nlinarith [Real.add_one_le_exp (1 / 4 : ℝ)]
        exact h1
      · have hm : (2 : ℝ) ≤ ((m' + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ m' + 2 by omega)
        have h1 : -(((m' + 2 : ℕ) : ℝ) ^ 2 / 4) ≤ -(1 / 4 : ℝ) * ((m' + 2 : ℕ) : ℝ) := by nlinarith
        calc Real.exp (-(((m' + 2 : ℕ) : ℝ) ^ 2 / 4))
            ≤ Real.exp (-(1 / 4 : ℝ) * ((m' + 2 : ℕ) : ℝ)) := Real.exp_le_exp.mpr h1
          _ = (Real.exp (-(1 / 4 : ℝ))) ^ (m' + 2) := by
              rw [mul_comm, ← Real.exp_nat_mul]
          _ ≤ (4 / 5 : ℝ) ^ (m' + 2) := by
              refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ _
              rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
              nlinarith [Real.add_one_le_exp (1 / 4 : ℝ)]

    have hsplit_K :
        ∑ k₂ ∈ K, Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4)) ≤
          1 + 2 * (∑ m ∈ Finset.Icc 1 (K.sup (fun k₂ => (k₁ - k₂).natAbs) + 1), (4 / 5 : ℝ) ^ m) := by
      let M := K.sup (fun k₂ => (k₁ - k₂).natAbs) + 1
      let K0 := K.filter (fun k₂ => k₂ = k₁)
      let Kp := K.filter (fun k₂ => k₁ < k₂)
      let Km := K.filter (fun k₂ => k₂ < k₁)
      have hdisj1 : Disjoint K0 Kp := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
      have hdisj2 : Disjoint (K0 ∪ Kp) Km := by
        rw [Finset.disjoint_union_left]
        exact ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega,
               Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega⟩
      have hunion : K = (K0 ∪ Kp) ∪ Km := by
        ext k₂; simp only [Finset.mem_union, Finset.mem_filter, K0, Kp, Km]
        constructor
        · intro hk; rcases lt_trichotomy k₂ k₁ with h | h | h
          · exact Or.inr ⟨hk, h⟩
          · exact Or.inl (Or.inl ⟨hk, h⟩)
          · exact Or.inl (Or.inr ⟨hk, h⟩)
        · rintro ((⟨hk, _⟩ | ⟨hk, _⟩) | ⟨hk, _⟩) <;> exact hk
      have h0 : ∑ k₂ ∈ K0, Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4)) ≤ 1 := by
        by_cases hmem : k₁ ∈ K
        · have : K0 = {k₁} := by
            ext x; simp only [K0, Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun h => h.2, fun h => ⟨h ▸ hmem, h⟩⟩
          rw [this]; simp
        · have : K0 = ∅ := by ext x; simp [K0]; intro hx heq; subst heq; exact hmem hx
          rw [this]; simp
      have hp_bd : ∑ k₂ ∈ Kp, Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4)) ≤
          ∑ m ∈ Finset.Icc 1 M, (4 / 5 : ℝ) ^ m := by
        calc ∑ k₂ ∈ Kp, Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4))
            ≤ ∑ k₂ ∈ Kp, (4 / 5 : ℝ) ^ ((k₁ - k₂).natAbs) := by
              refine Finset.sum_le_sum fun k₂ _ => ?_
              have hsq : (((k₁ - k₂ : ℤ) : ℝ)) ^ 2 = (((k₁ - k₂).natAbs : ℕ) : ℝ) ^ 2 := by
                rw [← sq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
              rw [hsq]; exact hexp_geom _
          _ = ∑ m ∈ Kp.image (fun k₂ => (k₁ - k₂).natAbs), (4 / 5 : ℝ) ^ m := by
              symm
              refine Finset.sum_image fun a ha b hb hab => ?_
              have ha' := (Finset.mem_filter.mp ha).2
              have hb' := (Finset.mem_filter.mp hb).2
              omega
          _ ≤ ∑ m ∈ Finset.Icc 1 M, (4 / 5 : ℝ) ^ m := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) (fun _ _ _ => by positivity)
              obtain ⟨k₂, hk₂, rfl⟩ := Finset.mem_image.mp hm
              have hk := Finset.mem_filter.mp hk₂
              have h1 : 1 ≤ (k₁ - k₂).natAbs := by omega
              have h2 : (k₁ - k₂).natAbs ≤ M := by
                have := Finset.le_sup (f := fun k => (k₁ - k).natAbs) hk.1
                dsimp [M]; omega
              exact Finset.mem_Icc.mpr ⟨h1, h2⟩
      have hm_bd : ∑ k₂ ∈ Km, Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4)) ≤
          ∑ m ∈ Finset.Icc 1 M, (4 / 5 : ℝ) ^ m := by
        calc ∑ k₂ ∈ Km, Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4))
            ≤ ∑ k₂ ∈ Km, (4 / 5 : ℝ) ^ ((k₁ - k₂).natAbs) := by
              refine Finset.sum_le_sum fun k₂ _ => ?_
              have hsq : (((k₁ - k₂ : ℤ) : ℝ)) ^ 2 = (((k₁ - k₂).natAbs : ℕ) : ℝ) ^ 2 := by
                rw [← sq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
              rw [hsq]; exact hexp_geom _
          _ = ∑ m ∈ Km.image (fun k₂ => (k₁ - k₂).natAbs), (4 / 5 : ℝ) ^ m := by
              symm
              refine Finset.sum_image fun a ha b hb hab => ?_
              have ha' := (Finset.mem_filter.mp ha).2
              have hb' := (Finset.mem_filter.mp hb).2
              omega
          _ ≤ ∑ m ∈ Finset.Icc 1 M, (4 / 5 : ℝ) ^ m := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) (fun _ _ _ => by positivity)
              obtain ⟨k₂, hk₂, rfl⟩ := Finset.mem_image.mp hm
              have hk := Finset.mem_filter.mp hk₂
              have h1 : 1 ≤ (k₁ - k₂).natAbs := by omega
              have h2 : (k₁ - k₂).natAbs ≤ M := by
                have := Finset.le_sup (f := fun k => (k₁ - k).natAbs) hk.1
                dsimp [M]; omega
              exact Finset.mem_Icc.mpr ⟨h1, h2⟩
      have hsum_eq : ∑ k₂ ∈ K, Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4)) =
          (∑ k₂ ∈ K0, Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4))) +
          (∑ k₂ ∈ Kp, Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4))) +
          (∑ k₂ ∈ Km, Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4))) := by
        rw [hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
      rw [hsum_eq]
      dsimp only [M] at hp_bd hm_bd
      linarith only [h0, hp_bd, hm_bd]
    have hgeom_le : ∀ M : ℕ, ∑ m ∈ Finset.Icc 1 M, (4 / 5 : ℝ) ^ m ≤ 4 := by
      intro M
      have hsub : Finset.Icc 1 M ⊆ Finset.range (M + 1) := by
        intro m hm; exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hm).2; omega)
      have hsum : ∑ m ∈ Finset.range (M + 1), (4 / 5 : ℝ) ^ m ≤ 5 := by
        rw [geom_sum_eq (by norm_num : (4 / 5 : ℝ) ≠ 1)]
        have hnn : (0 : ℝ) ≤ (4 / 5 : ℝ) ^ (M + 1) := by positivity
        have hrew : ((4 / 5 : ℝ) ^ (M + 1) - 1) / ((4 / 5 : ℝ) - 1) = 5 * (1 - (4 / 5 : ℝ) ^ (M + 1)) := by ring
        rw [hrew]
        linarith
      have h0 : ∑ m ∈ Finset.Icc 1 M, (4 / 5 : ℝ) ^ m + 1 ≤ ∑ m ∈ Finset.range (M + 1), (4 / 5 : ℝ) ^ m := by
        have hdisj : Disjoint (Finset.Icc 1 M) {0} := by
          rw [Finset.disjoint_singleton_right]; simp
        have hsub2 : Finset.Icc 1 M ∪ {0} ⊆ Finset.range (M + 1) := by
          intro m hm
          rcases Finset.mem_union.mp hm with h1 | h2
          · exact hsub h1
          · rw [Finset.mem_singleton.mp h2]; simp
        calc ∑ m ∈ Finset.Icc 1 M, (4 / 5 : ℝ) ^ m + 1
            = ∑ m ∈ Finset.Icc 1 M ∪ {0}, (4 / 5 : ℝ) ^ m := by
                rw [Finset.sum_union hdisj, Finset.sum_singleton, pow_zero]
          _ ≤ ∑ m ∈ Finset.range (M + 1), (4 / 5 : ℝ) ^ m :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ => by positivity)
      linarith

    have htight : ∑ m ∈ Finset.Icc 1 (K.sup (fun k₂ => (k₁ - k₂).natAbs) + 1), (4 / 5 : ℝ) ^ m ≤ 4 :=
      hgeom_le _
    linarith [hsplit_K, htight]

  have hrow_exp9 : ∀ k₁ : ℤ, ∑ k₂ ∈ K, Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4)) ≤ 9 := by
    intro k₁; linarith [hrow_exp k₁]
  have hquad :
      ∑ k₁ ∈ K, ∑ k₂ ∈ K, A k₁ * A k₂ * Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4)) ≤
        9 * ∑ k ∈ K, (A k) ^ 2 := by
    have h1 : ∀ k₁ ∈ K, ∀ k₂ ∈ K,
        A k₁ * A k₂ * Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4)) ≤
          ((A k₁) ^ 2 / 2 + (A k₂) ^ 2 / 2) * Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4)) := by
      intro k₁ _ k₂ _
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (A k₁ - A k₂)]) (Real.exp_pos _).le
    have hsum1 :
        ∑ k₁ ∈ K, ∑ k₂ ∈ K, A k₁ * A k₂ * Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4)) ≤
        (∑ k₁ ∈ K, ((A k₁) ^ 2 / 2) * ∑ k₂ ∈ K, Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4))) +
        (∑ k₂ ∈ K, ((A k₂) ^ 2 / 2) * ∑ k₁ ∈ K, Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4))) := by
      calc ∑ k₁ ∈ K, ∑ k₂ ∈ K, A k₁ * A k₂ * Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4))
          ≤ ∑ k₁ ∈ K, ∑ k₂ ∈ K, (((A k₁) ^ 2 / 2) * Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4)) +
              ((A k₂) ^ 2 / 2) * Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4))) := by
            refine Finset.sum_le_sum fun k₁ hk₁ => Finset.sum_le_sum fun k₂ hk₂ => ?_
            exact (h1 k₁ hk₁ k₂ hk₂).trans_eq (by ring)
        _ = (∑ k₁ ∈ K, ∑ k₂ ∈ K, ((A k₁) ^ 2 / 2) * Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4))) +
            (∑ k₁ ∈ K, ∑ k₂ ∈ K, ((A k₂) ^ 2 / 2) * Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4))) := by
            simp_rw [Finset.sum_add_distrib]
        _ = _ := by
            congr 1
            · refine Finset.sum_congr rfl fun k₁ _ => (Finset.mul_sum _ _ _).symm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k₂ _ => (Finset.mul_sum _ _ _).symm
    have hsym : ∀ k₂ : ℤ, ∑ k₁ ∈ K, Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4)) ≤ 9 := by
      intro k₂
      have heq : ∀ k₁ : ℤ, Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4)) =
          Real.exp (-(((k₂ - k₁ : ℤ) : ℝ) ^ 2 / 4)) := by
        intro k₁; congr 2; push_cast; ring
      simp_rw [heq]; exact hrow_exp9 k₂
    have h2 : (∑ k₁ ∈ K, ((A k₁) ^ 2 / 2) * ∑ k₂ ∈ K, Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4))) ≤
        (9 / 2) * ∑ k ∈ K, (A k) ^ 2 := by
      calc _ ≤ ∑ k₁ ∈ K, ((A k₁) ^ 2 / 2) * 9 :=
              Finset.sum_le_sum fun k₁ _ => mul_le_mul_of_nonneg_left (hrow_exp9 k₁) (by positivity)
        _ = (9 / 2) * ∑ k ∈ K, (A k) ^ 2 := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    have h3 : (∑ k₂ ∈ K, ((A k₂) ^ 2 / 2) * ∑ k₁ ∈ K, Real.exp (-(((k₁ - k₂ : ℤ) : ℝ) ^ 2 / 4))) ≤
        (9 / 2) * ∑ k ∈ K, (A k) ^ 2 := by
      calc _ ≤ ∑ k₂ ∈ K, ((A k₂) ^ 2 / 2) * 9 :=
              Finset.sum_le_sum fun k₂ _ => mul_le_mul_of_nonneg_left (hsym k₂) (by positivity)
        _ = (9 / 2) * ∑ k ∈ K, (A k) ^ 2 := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    linarith

  have hconst : Real.exp 2 * Real.sqrt (2 * Real.pi) * Real.exp 1 * 9 ≤ 500 := by
    have he1 : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
    have he3 : Real.exp 2 * Real.exp 1 ≤ 21 := by
      rw [← Real.exp_add, show (2 : ℝ) + 1 = (3 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      have : (2.72 : ℝ) ^ 3 ≤ 21 := by norm_num
      exact (pow_le_pow_left₀ (Real.exp_pos _).le he1 3).trans this
    have hpi : Real.sqrt (2 * Real.pi) ≤ 2.6 := by
      have : 2 * Real.pi ≤ 2.6 ^ 2 := by linarith [Real.pi_lt_d4]
      exact (Real.sqrt_le_sqrt this).trans (by rw [Real.sqrt_sq (by norm_num)])
    nlinarith [Real.exp_pos 2, Real.exp_pos 1, Real.sqrt_nonneg (2 * Real.pi)]
  calc ∫ u in a..b, ‖f u‖ ^ 2
      ≤ Real.exp 2 * (Real.sqrt (2 * Real.pi) * (Real.exp 1 * (9 * ∑ k ∈ K, (A k) ^ 2))) := by
        exact hstep1.trans (mul_le_mul_of_nonneg_left
          (hint_full.trans (mul_le_mul_of_nonneg_left (hbin_sum.trans (mul_le_mul_of_nonneg_left hquad (Real.exp_pos _).le))
            (Real.sqrt_nonneg _))) (Real.exp_pos _).le)
    _ = (Real.exp 2 * Real.sqrt (2 * Real.pi) * Real.exp 1 * 9) * ∑ k ∈ K, (A k) ^ 2 := by ring
    _ ≤ 500 * ∑ k ∈ K, (A k) ^ 2 :=
        mul_le_mul_of_nonneg_right hconst (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end Q311SingleN2sSelberg

end

end

section

-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,3,5,15).
-- Short character sums adapted from goldbach-proofs 7e36bd867,
-- SingleNGeneral2sEnergyGrh (SelbergExplicitCore, SelbergGrhMeanSquare) and
-- alexivy, KcOmegaVeryShortAsymptotic (MinorArcsChar, MinorArcs).

open Complex Real MeasureTheory Set Filter Finset DirichletCharacter
open GoldbachR581 GoldbachR581.Triangular GoldbachZeroCount
open scoped BigOperators

noncomputable section

namespace Q311SingleN2sSelberg

private lemma continuousAt_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (x : ℝ)
    (h : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y => ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma hasDerivAt_ofReal_cpow_const {x : ℝ} (hx : 0 < x) (c : ℂ) :
    HasDerivAt (fun y : ℝ => ((y : ℂ) ^ c)) (c * ((x : ℂ) ^ (c - 1))) x := by
  have heq : (fun y : ℝ => ((y : ℂ) ^ c)) =ᶠ[nhds x] (fun y : ℝ => Complex.exp (c * (Real.log y : ℂ))) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy => by
      dsimp only
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'), ← Complex.ofReal_log hy.le, mul_comm]
  have hd_log : HasDerivAt (fun y : ℝ => (Real.log y : ℂ)) ((x⁻¹ : ℝ) : ℂ) x :=
    (Real.hasDerivAt_log hx.ne').ofReal_comp
  have hd_exp : HasDerivAt (fun y : ℝ => Complex.exp (c * (Real.log y : ℂ)))
      (Complex.exp (c * (Real.log x : ℂ)) * (c * ((x⁻¹ : ℝ) : ℂ))) x :=
    (hd_log.const_mul c).cexp
  have hval : Complex.exp (c * (Real.log x : ℂ)) * (c * ((x⁻¹ : ℝ) : ℂ)) = c * ((x : ℂ) ^ (c - 1)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'), ← Complex.ofReal_log hx.le]
    have hlogx : Complex.exp (-(Real.log x : ℂ)) = ((x⁻¹ : ℝ) : ℂ) := by
      rw [Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hx, Complex.ofReal_inv]
    rw [show (Real.log x : ℂ) * (c - 1) = c * (Real.log x : ℂ) + -(Real.log x : ℂ) by ring,
      Complex.exp_add, hlogx]; ring
  rw [hval] at hd_exp
  exact hd_exp.congr_of_eventuallyEq heq

private lemma continuousAt_ofReal_cpow_const {x : ℝ} (hx : 0 < x) (c : ℂ) :
    ContinuousAt (fun y : ℝ => ((y : ℂ) ^ c)) x :=
  (hasDerivAt_ofReal_cpow_const hx c).continuousAt

private lemma continuousAt_ofReal_add_cpow_const {a x : ℝ} (hx : 0 < a + x) (c : ℂ) :
    ContinuousAt (fun y : ℝ => (((a + y : ℝ) : ℂ) ^ c)) x :=
  (continuousAt_ofReal_cpow_const hx c).comp (f := fun y : ℝ => a + y) (continuousAt_const.add continuousAt_id)

private lemma continuousAt_ofReal_add_right_cpow_const {a x : ℝ} (hx : 0 < x + a) (c : ℂ) :
    ContinuousAt (fun y : ℝ => (((y + a : ℝ) : ℂ) ^ c)) x :=
  (continuousAt_ofReal_cpow_const hx c).comp (f := fun y : ℝ => y + a) (continuousAt_id.add continuousAt_const)

private lemma continuousOn_zero_diff_sum (Z : Finset ℂ) (c : ℂ → ℂ) {a b h : ℝ} (ha : 0 < a) (hh : 0 ≤ h) :
    ContinuousOn (fun x : ℝ => ‖∑ ρ ∈ Z, c ρ * ((((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ))‖ ^ 2) (Set.Icc a b) := by
  refine (ContinuousOn.norm ?_).pow 2
  intro x hx
  refine (continuousAt_sum_finset Z _ x fun ρ _ => ?_).continuousWithinAt
  exact continuousAt_const.mul ((continuousAt_ofReal_add_right_cpow_const (by linarith [hx.1]) ρ).sub
    (continuousAt_ofReal_cpow_const (by linarith [hx.1]) ρ))

private lemma intervalIntegrable_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (a b : ℝ)
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (a b : ℝ)
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (h i (Finset.mem_insert_self i s))
      (intervalIntegrable_sum_finset s f a b fun j hj => h j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => h j (Finset.mem_insert_of_mem hj)]

private lemma log_24_le_4 : Real.log (24 : ℝ) ≤ 4 := by
  have h24 : (24 : ℝ) ≤ Real.exp 4 := by
    have := Real.exp_one_gt_d9
    rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    calc (24 : ℝ) ≤ (2.7 : ℝ) ^ 4 := by norm_num
      _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
  rw [← Real.log_exp 4]
  exact Real.log_le_log (by norm_num) h24

private lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have h1 := Real.exp_one_lt_d9
  have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma telescoping_inv_sq_sum (a b : ℕ) (ha : 2 ≤ a) :
    ∑ m ∈ Finset.Icc a b, (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 1 / ((a : ℝ) - 1) := by
  have haR : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hpt : ∀ m ∈ Finset.Icc a b, (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 1 / ((m : ℝ) - 1) - 1 / (m : ℝ) := by
    intro m hm
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by have := (Finset.mem_Icc.mp hm).1; exact_mod_cast (show 2 ≤ m by omega)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    rw [div_sub_div _ _ hm1_pos.ne' hm_pos.ne', div_le_div_iff₀ (sq_pos_of_pos hm_pos) (mul_pos hm1_pos hm_pos)]
    nlinarith only [hm2]
  refine (Finset.sum_le_sum hpt).trans ?_
  by_cases hle : a ≤ b
  · have heq : ∀ n : ℕ, a ≤ n → ∑ m ∈ Finset.Icc a n, (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) =
        1 / ((a : ℝ) - 1) - 1 / (n : ℝ) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih]
        push_cast; ring
    rw [heq b hle]
    have hnn : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
    linarith
  · rw [Finset.Icc_eq_empty hle, Finset.sum_empty]
    exact div_nonneg zero_le_one (by linarith)

private lemma selberg_low_zero_L2 (hGRH : GRHProp) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {X h δ T : ℝ} (hX : 1000 ≤ X) (hqX : (q : ℝ) ≤ X) (hh1 : 1 ≤ h) (hhX : h ≤ X / 100)
    (hδpos : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (Z : Finset ℂ) (hZ : ∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ T ∧ χ.LFunction s = 0) :
    let Z_lo := Z.filter (fun ρ => |ρ.im| ≤ X / h)
    let mult (ρ : ℂ) : ℂ := ((analyticOrderNatAt χ.LFunction ρ : ℕ) : ℂ)
    let S_lo (x : ℝ) : ℂ := ∑ ρ ∈ Z_lo, mult ρ * ((((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) * mellin δ ρ / ρ)
    ∫ x in (X / 8)..(2 * X), ‖S_lo x‖ ^ 2 ≤
      500 * 4 * (3 * (zetaLowZeroConst + 40)) ^ 2 * h * X * (Real.log X) ^ 2 := by
  intro Z_lo mult S_lo
  classical
  have hXpos : 0 < X := by linarith
  have hlogX_ge4 : 4 ≤ Real.log X := by
    have h2 : Real.exp 4 < 100 := by
      have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      calc (Real.exp 1) ^ 4 < (2.72 : ℝ) ^ 4 := pow_lt_pow_left₀ he1 (Real.exp_pos _).le (by omega)
        _ < 100 := by norm_num
    have h3 : 4 < Real.log 100 := by rw [← Real.log_exp 4]; exact Real.log_lt_log (Real.exp_pos 4) h2
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 100) (show (100 : ℝ) ≤ X by linarith)]
  have hmellin_le2 : ∀ ρ ∈ Z, ‖mellin δ ρ‖ ≤ 2 := by
    intro ρ hρ
    have hρZ := (hZ ρ).mp hρ
    have hre : ρ.re = 1 / 2 := hGRH q χ ρ hρZ.1 hρZ.2.1 hρZ.2.2.2
    have hne : ρ ≠ 0 := fun h' => by simp [h'] at hρZ
    refine (norm_mellin_le_exp hδpos hne).trans ?_
    rw [hre, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
    exact (Real.exp_le_exp.mpr (by linarith)).trans exp_half_le_two
  let F (y : ℝ) : ℂ := ∑ ρ ∈ Z_lo, (mult ρ * mellin δ ρ) * ((y : ℂ) ^ (ρ - 1))
  have hftc : ∀ (x : ℝ), X / 8 ≤ x → S_lo x = ∫ τ in (0 : ℝ)..h, F (x + τ) := by
    intro x hx
    dsimp only [S_lo, F]
    rw [intervalIntegral_sum_finset]
    · refine Finset.sum_congr rfl fun ρ hρ => ?_
      rw [intervalIntegral.integral_const_mul]
      have hρZ := (hZ ρ).mp (Finset.mem_filter.mp hρ).1
      have hρne : ρ ≠ 0 := fun h' => by simp [h'] at hρZ
      have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) h,
          HasDerivAt (fun t : ℝ => (((x + t : ℝ) : ℂ) ^ ρ) / ρ) (((x + τ : ℝ) : ℂ) ^ (ρ - 1)) τ := by
        intro τ hτ
        rw [Set.uIcc_of_le (by linarith)] at hτ
        have hpos : 0 < x + τ := by linarith [hτ.1]
        have h2 : HasDerivAt (fun t : ℝ => (((x + t : ℝ) : ℂ) ^ ρ)) (ρ * (((x + τ : ℝ) : ℂ) ^ (ρ - 1))) τ := by
          have hadd : HasDerivAt (fun t : ℝ => x + t) 1 τ := by simpa using (hasDerivAt_id τ).const_add x
          have hc := (hasDerivAt_ofReal_cpow_const hpos ρ).scomp τ hadd
          simpa only [Function.comp_def, one_smul] using hc
        convert h2.div_const ρ using 1
        field_simp [hρne]
      have hcont_t : ContinuousOn (fun τ : ℝ => (((x + τ : ℝ) : ℂ) ^ (ρ - 1))) (Set.uIcc 0 h) := by
        intro τ hτ
        rw [Set.uIcc_of_le (by linarith)] at hτ
        exact (continuousAt_ofReal_add_cpow_const (by linarith [hτ.1]) (ρ - 1)).continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_t.intervalIntegrable]
      simp only [add_zero]; ring
    · intro ρ _
      have hcont_t : ContinuousOn (fun τ : ℝ => (mult ρ * mellin δ ρ) * (((x + τ : ℝ) : ℂ) ^ (ρ - 1))) (Set.uIcc 0 h) := by
        intro τ hτ
        rw [Set.uIcc_of_le (by linarith)] at hτ
        exact (continuousAt_const.mul (continuousAt_ofReal_add_cpow_const (by linarith [hτ.1]) (ρ - 1))).continuousWithinAt
      exact hcont_t.intervalIntegrable
  have hF_cont : ContinuousOn F (Set.Icc (X / 8) (3 * X)) := by
    intro y hy
    refine (continuousAt_sum_finset Z_lo _ y fun ρ _ => ?_).continuousWithinAt
    exact continuousAt_const.mul (continuousAt_ofReal_cpow_const (by linarith [hy.1]) (ρ - 1))
  have hcs_tau : ∀ x ∈ Set.Icc (X / 8) (2 * X),
      ‖S_lo x‖ ^ 2 ≤ h * ∫ τ in (0 : ℝ)..h, ‖F (x + τ)‖ ^ 2 := by
    intro x hx
    rw [hftc x hx.1]
    have hcont_tau : ContinuousOn (fun τ : ℝ => F (x + τ)) (Set.Icc 0 h) :=
      hF_cont.comp (continuous_const.add continuous_id).continuousOn
        (fun t ht => ⟨by linarith [hx.1, ht.1], by linarith [hx.2, ht.2]⟩)
    have hI1 : IntervalIntegrable (fun τ => ‖F (x + τ)‖) volume 0 h :=
      hcont_tau.norm.intervalIntegrable_of_Icc (by linarith)
    have hI2 : IntervalIntegrable (fun τ => ‖F (x + τ)‖ ^ 2) volume 0 h :=
      (hcont_tau.norm.pow 2).intervalIntegrable_of_Icc (by linarith)
    have hnorm_le : ‖∫ τ in (0 : ℝ)..h, F (x + τ)‖ ≤ ∫ τ in (0 : ℝ)..h, ‖F (x + τ)‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by linarith)
    have hcs : (∫ τ in (0 : ℝ)..h, ‖F (x + τ)‖) ^ 2 ≤ h * ∫ τ in (0 : ℝ)..h, ‖F (x + τ)‖ ^ 2 := by
      have hvar : 0 ≤ ∫ τ in (0 : ℝ)..h, (h * ‖F (x + τ)‖ - ∫ t in (0 : ℝ)..h, ‖F (x + t)‖) ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
      set I := ∫ t in (0 : ℝ)..h, ‖F (x + t)‖
      have hexp : ∀ τ, (h * ‖F (x + τ)‖ - I) ^ 2 =
          h ^ 2 * ‖F (x + τ)‖ ^ 2 - 2 * h * I * ‖F (x + τ)‖ + I ^ 2 := fun τ => by ring
      simp_rw [hexp] at hvar
      rw [intervalIntegral.integral_add ((hI2.const_mul _).sub (hI1.const_mul _)) intervalIntegrable_const,
        intervalIntegral.integral_sub (hI2.const_mul _) (hI1.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hvar
      nlinarith only [hvar, hh1]
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hcs
  have hcont2 : ContinuousOn (fun p : ℝ × ℝ => ‖F (p.1 + p.2)‖ ^ 2) (Set.Icc (X / 8) (2 * X) ×ˢ Set.Icc 0 h) := by
    refine (hF_cont.comp (by fun_prop : Continuous fun p : ℝ × ℝ => p.1 + p.2).continuousOn ?_).norm.pow 2
    rintro ⟨x, τ⟩ ⟨hx, hτ⟩; exact ⟨by linarith [hx.1, hτ.1], by linarith [hx.2, hτ.2]⟩
  have hint2 : IntegrableOn (fun p : ℝ × ℝ => ‖F (p.1 + p.2)‖ ^ 2) (Set.Ioc (X / 8) (2 * X) ×ˢ Set.Ioc 0 h) (volume.prod volume) :=
    (hcont2.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hint_r : Integrable (Function.uncurry fun x τ => ‖F (x + τ)‖ ^ 2)
      ((volume.restrict (Set.Ioc (X / 8) (2 * X))).prod (volume.restrict (Set.Ioc 0 h))) := by
    rw [Measure.prod_restrict]; exact hint2
  have hFub :
      ∫ x in (X / 8)..(2 * X), (∫ τ in (0 : ℝ)..h, ‖F (x + τ)‖ ^ 2) =
      ∫ τ in (0 : ℝ)..h, (∫ x in (X / 8)..(2 * X), ‖F (x + τ)‖ ^ 2) := by
    simp_rw [intervalIntegral.integral_of_le (show X / 8 ≤ 2 * X by linarith),
      intervalIntegral.integral_of_le (show (0 : ℝ) ≤ h by linarith)]
    exact MeasureTheory.integral_integral_swap hint_r
  have hF_L2 :
      ∫ y in (X / 8)..(3 * X), ‖F y‖ ^ 2 ≤
        500 * 4 * (3 * (zetaLowZeroConst + 40)) ^ 2 * (X / h) * (Real.log X) ^ 2 := by
    have hlog_le : Real.log (X / 8) ≤ Real.log (3 * X) := Real.log_le_log (by linarith) (by linarith)
    have hsub_u :
        ∫ y in (X / 8)..(3 * X), ‖F y‖ ^ 2 =
        ∫ u in Real.log (X / 8)..Real.log (3 * X),
          ‖∑ ρ ∈ Z_lo, (mult ρ * mellin δ ρ) * Complex.exp (((ρ.im * u : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
      have hF_exp_cont : ContinuousOn (fun y => ‖F y‖ ^ 2) (Real.exp '' Set.uIcc (Real.log (X / 8)) (Real.log (3 * X))) := by
        refine (hF_cont.mono ?_).norm.pow 2
        intro y hy
        rcases hy with ⟨u, hu, rfl⟩
        rw [Set.uIcc_of_le hlog_le] at hu
        exact ⟨by rw [← Real.exp_log (show 0 < X / 8 by linarith)]; exact Real.exp_le_exp.mpr hu.1,
               by rw [← Real.exp_log (show 0 < 3 * X by linarith)]; exact Real.exp_le_exp.mpr hu.2⟩
      have hch := intervalIntegral.integral_comp_mul_deriv'
        (a := Real.log (X / 8)) (b := Real.log (3 * X))
        (f := Real.exp) (f' := Real.exp) (g := fun y => ‖F y‖ ^ 2)
        (fun u _ => Real.hasDerivAt_exp u)
        Real.continuous_exp.continuousOn hF_exp_cont
      rw [Real.exp_log (by linarith), Real.exp_log (by linarith)] at hch
      rw [← hch]
      refine intervalIntegral.integral_congr fun u _ => ?_
      have heq_sum :
          F (Real.exp u) = ((Real.exp (-(u / 2)) : ℝ) : ℂ) *
            ∑ ρ ∈ Z_lo, (mult ρ * mellin δ ρ) * Complex.exp (((ρ.im * u : ℝ) : ℂ) * Complex.I) := by
        dsimp only [F]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ρ hρ => ?_
        have hρZ := (hZ ρ).mp (Finset.mem_filter.mp hρ).1
        have hre : ρ.re = 1 / 2 := hGRH q χ ρ hρZ.1 hρZ.2.1 hρZ.2.2.2
        have hcp : ((Real.exp u : ℝ) : ℂ) ^ (ρ - 1) =
            ((Real.exp (-(u / 2)) : ℝ) : ℂ) * Complex.exp (((ρ.im * u : ℝ) : ℂ) * Complex.I) := by
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'),
            ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp, Complex.ofReal_exp, ← Complex.exp_add]
          congr 1; apply Complex.ext <;> simp [hre] <;> ring
        rw [hcp]; ring
      dsimp only [Function.comp_apply]
      rw [mul_comm, heq_sum, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        ← Real.exp_nat_mul, show (2 : ℕ) * -(u / 2) = -u by push_cast; ring, ← mul_assoc,
        ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rw [hsub_u]
    have hlog_len : Real.log (3 * X) - Real.log (X / 8) ≤ 4 := by
      rw [← Real.log_div (by linarith) (by linarith), show 3 * X / (X / 8) = 24 by field_simp [hXpos.ne']; ring]
      exact log_24_le_4
    refine (gaussian_exp_sum_L2_bound Z_lo (fun ρ => mult ρ * mellin δ ρ) _ _ hlog_le hlog_len).trans ?_
    let K_lo := Z_lo.image (fun ρ => ⌊ρ.im⌋)
    have hcard_K : (K_lo.card : ℝ) ≤ 3 * (X / h) := by
      have hsub_K : K_lo ⊆ Finset.Icc (-⌊X / h⌋ - 1) ⌊X / h⌋ := by
        intro k hk
        obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hk
        have h1 : -(X / h) ≤ ρ.im ∧ ρ.im ≤ X / h := abs_le.mp (Finset.mem_filter.mp hρ).2
        refine Finset.mem_Icc.mpr ⟨?_, Int.floor_le_floor h1.2⟩
        have hlt := Int.lt_floor_add_one (X / h)
        exact Int.le_floor.mpr (by push_cast; linarith)
      have hle_c : K_lo.card ≤ (Finset.Icc (-⌊X / h⌋ - 1) ⌊X / h⌋).card := Finset.card_le_card hsub_K
      have hXh100 : (100 : ℝ) ≤ X / h := (le_div_iff₀ (by linarith)).mpr (by linarith)
      have hfl_pos : (0 : ℤ) ≤ ⌊X / h⌋ := Int.floor_nonneg.mpr (by positivity)
      have hcard_icc : ((Finset.Icc (-⌊X / h⌋ - 1) ⌊X / h⌋).card : ℝ) = 2 * ((⌊X / h⌋ : ℤ) : ℝ) + 2 := by
        rw [Int.card_Icc]
        have hZeq : (((⌊X / h⌋ + 1 - (-⌊X / h⌋ - 1)).toNat : ℕ) : ℤ) = 2 * ⌊X / h⌋ + 2 := by
          rw [Int.toNat_of_nonneg (by omega)]; omega
        have hReq : (((⌊X / h⌋ + 1 - (-⌊X / h⌋ - 1)).toNat : ℕ) : ℝ) = ((2 * ⌊X / h⌋ + 2 : ℤ) : ℝ) := by
          exact_mod_cast hZeq
        rw [hReq]; push_cast; ring
      have hfl_le : ((⌊X / h⌋ : ℤ) : ℝ) ≤ X / h := Int.floor_le _
      have hcast : (K_lo.card : ℝ) ≤ ((Finset.Icc (-⌊X / h⌋ - 1) ⌊X / h⌋).card : ℝ) := by exact_mod_cast hle_c
      linarith only [hcast, hcard_icc, hfl_le, hXh100]
    have hbin_bd : ∀ k ∈ K_lo,
        (∑ ρ ∈ Z_lo.filter (fun ρ => ⌊ρ.im⌋ = k), ‖mult ρ * mellin δ ρ‖) ≤
          2 * (zetaLowZeroConst + 40) * Real.log X := by
      intro k hk
      obtain ⟨ρ₀, hρ₀, rfl⟩ := Finset.mem_image.mp hk
      have hρ₀_im : |ρ₀.im| ≤ X / h := (Finset.mem_filter.mp hρ₀).2
      have hterm : ∑ ρ ∈ Z_lo.filter (fun ρ => ⌊ρ.im⌋ = ⌊ρ₀.im⌋), ‖mult ρ * mellin δ ρ‖ ≤
          2 * ((∑ ρ ∈ Z_lo.filter (fun ρ => ⌊ρ.im⌋ = ⌊ρ₀.im⌋), analyticOrderNatAt χ.LFunction ρ : ℕ) : ℝ) := by
        rw [Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun ρ hρ => ?_
        rw [norm_mul, Complex.norm_natCast]
        have h2 := hmellin_le2 ρ (Finset.mem_filter.mp (Finset.mem_filter.mp hρ).1).1
        nlinarith only [h2, Nat.cast_nonneg (α := ℝ) (analyticOrderNatAt χ.LFunction ρ)]
      have hcnt : ((∑ ρ ∈ Z_lo.filter (fun ρ => ⌊ρ.im⌋ = ⌊ρ₀.im⌋), analyticOrderNatAt χ.LFunction ρ : ℕ) : ℝ) ≤
          zetaLowZeroConst + 5 * Real.log (96 * (q : ℝ) * (|((⌊ρ₀.im⌋ : ℤ) : ℝ) + 1 / 2| + 3)) := by
        refine primitive_unit_zero_count_all χ hχ ((⌊ρ₀.im⌋ : ℝ) + 1 / 2) _ fun z hz => ?_
        have hzf := Finset.mem_filter.mp hz
        have hzZ := (hZ z).mp (Finset.mem_filter.mp hzf.1).1
        have hre : z.re = 1 / 2 := hGRH q χ z hzZ.1 hzZ.2.1 hzZ.2.2.2
        have h1 : ((⌊ρ₀.im⌋ : ℤ) : ℝ) ≤ z.im := by rw [← hzf.2]; exact Int.floor_le _
        have h2 : z.im < ((⌊ρ₀.im⌋ : ℤ) : ℝ) + 1 := by rw [← hzf.2]; exact Int.lt_floor_add_one _
        exact ⟨hre, abs_le.mpr ⟨by linarith, by linarith⟩, hzZ.2.2.2⟩
      have harg : 96 * (q : ℝ) * (|((⌊ρ₀.im⌋ : ℤ) : ℝ) + 1 / 2| + 3) ≤ X ^ 4 := by
        have hk_abs : |((⌊ρ₀.im⌋ : ℤ) : ℝ) + 1 / 2| ≤ X + 2 := by
          have h1 : (⌊ρ₀.im⌋ : ℝ) ≤ ρ₀.im ∧ ρ₀.im < (⌊ρ₀.im⌋ : ℝ) + 1 := ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
          have h3 := abs_le.mp (hρ₀_im.trans (div_le_self hXpos.le hh1))
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hqnn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
        have hX2 : X ^ 2 ≤ X ^ 3 := by nlinarith only [hX]
        have hX3 : 100 * X ^ 2 ≤ X ^ 4 := by nlinarith only [hX, hX2]
        nlinarith only [hk_abs, hqnn, hqX, hX, hX3]
      have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
      have hlog_arg : Real.log (96 * (q : ℝ) * (|((⌊ρ₀.im⌋ : ℤ) : ℝ) + 1 / 2| + 3)) ≤ 4 * Real.log X := by
        calc _ ≤ Real.log (X ^ 4) := Real.log_le_log (by positivity) harg
          _ = 4 * Real.log X := by rw [Real.log_pow]; norm_num
      have hz0 := zetaLowZeroConst_nonneg
      nlinarith only [hterm, hcnt, hlog_arg, hlogX_ge4, hz0]
    have hsum_K : ∑ k ∈ K_lo, (∑ ρ ∈ Z_lo.filter (fun ρ => ⌊ρ.im⌋ = k), ‖mult ρ * mellin δ ρ‖) ^ 2 ≤
        (3 * (X / h)) * (2 * (zetaLowZeroConst + 40) * Real.log X) ^ 2 := by
      calc ∑ k ∈ K_lo, (∑ ρ ∈ Z_lo.filter (fun ρ => ⌊ρ.im⌋ = k), ‖mult ρ * mellin δ ρ‖) ^ 2
          ≤ ∑ _k ∈ K_lo, (2 * (zetaLowZeroConst + 40) * Real.log X) ^ 2 :=
            Finset.sum_le_sum fun k hk => pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) (hbin_bd k hk) 2
        _ = (K_lo.card : ℝ) * (2 * (zetaLowZeroConst + 40) * Real.log X) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (3 * (X / h)) * (2 * (zetaLowZeroConst + 40) * Real.log X) ^ 2 :=
            mul_le_mul_of_nonneg_right hcard_K (sq_nonneg _)
    have hz0 := zetaLowZeroConst_nonneg
    have hXh_nn : 0 ≤ X / h := div_nonneg hXpos.le (by linarith)
    have hlog_sq : 0 ≤ (Real.log X) ^ 2 := sq_nonneg _
    have hmul : 500 * ((3 * (X / h)) * (2 * (zetaLowZeroConst + 40) * Real.log X) ^ 2) ≤
        500 * 4 * (3 * (zetaLowZeroConst + 40)) ^ 2 * (X / h) * (Real.log X) ^ 2 := by
      have hcoef : 500 * 3 * (2 * (zetaLowZeroConst + 40)) ^ 2 ≤ 500 * 4 * (3 * (zetaLowZeroConst + 40)) ^ 2 := by
        nlinarith only [hz0]
      have hr1 : 500 * ((3 * (X / h)) * (2 * (zetaLowZeroConst + 40) * Real.log X) ^ 2) =
          (500 * 3 * (2 * (zetaLowZeroConst + 40)) ^ 2) * ((X / h) * (Real.log X) ^ 2) := by ring
      have hr2 : 500 * 4 * (3 * (zetaLowZeroConst + 40)) ^ 2 * (X / h) * (Real.log X) ^ 2 =
          (500 * 4 * (3 * (zetaLowZeroConst + 40)) ^ 2) * ((X / h) * (Real.log X) ^ 2) := by ring
      rw [hr1, hr2]
      exact mul_le_mul_of_nonneg_right hcoef (mul_nonneg hXh_nn hlog_sq)
    exact (mul_le_mul_of_nonneg_left hsum_K (by norm_num)).trans hmul
  have hS_lo_cont : ContinuousOn (fun x => ‖S_lo x‖ ^ 2) (Set.Icc (X / 8) (2 * X)) := by
    refine (ContinuousOn.norm ?_).pow 2
    intro x hx
    refine (continuousAt_sum_finset Z_lo _ x fun ρ _ => ?_).continuousWithinAt
    exact continuousAt_const.mul ((ContinuousAt.sub
      (continuousAt_ofReal_add_right_cpow_const (by linarith [hx.1]) ρ)
      (continuousAt_ofReal_cpow_const (by linarith [hx.1]) ρ)).mul continuousAt_const |>.div_const _)
  have hinner_intg : IntervalIntegrable (fun x => h * ∫ τ in (0 : ℝ)..h, ‖F (x + τ)‖ ^ 2) volume (X / 8) (2 * X) := by
    apply IntervalIntegrable.const_mul
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    simp_rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ h by linarith)]
    exact hint_r.integral_prod_left
  have houter_intg : IntervalIntegrable (fun τ => ∫ x in (X / 8)..(2 * X), ‖F (x + τ)‖ ^ 2) volume 0 h := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    simp_rw [intervalIntegral.integral_of_le (show X / 8 ≤ 2 * X by linarith)]
    exact hint_r.integral_prod_right
  calc ∫ x in (X / 8)..(2 * X), ‖S_lo x‖ ^ 2
      ≤ ∫ x in (X / 8)..(2 * X), h * ∫ τ in (0 : ℝ)..h, ‖F (x + τ)‖ ^ 2 :=
        intervalIntegral.integral_mono_on (by linarith) (hS_lo_cont.intervalIntegrable_of_Icc (by linarith)) hinner_intg hcs_tau
    _ = h * ∫ τ in (0 : ℝ)..h, ∫ x in (X / 8)..(2 * X), ‖F (x + τ)‖ ^ 2 := by
        rw [intervalIntegral.integral_const_mul, hFub]
    _ ≤ h * ∫ _τ in (0 : ℝ)..h, ∫ y in (X / 8)..(3 * X), ‖F y‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        refine intervalIntegral.integral_mono_on (by linarith) houter_intg intervalIntegrable_const fun τ hτ => ?_
        rw [intervalIntegral.integral_comp_add_right (fun y => ‖F y‖ ^ 2) τ]
        exact intervalIntegral.integral_mono_interval (by linarith [hτ.1]) (by linarith [hτ.2, hhX])
          (by linarith [hτ.2, hhX]) (Filter.Eventually.of_forall fun _ => sq_nonneg _)
          ((hF_cont.norm.pow 2).intervalIntegrable_of_Icc (by linarith))
    _ = h ^ 2 * ∫ y in (X / 8)..(3 * X), ‖F y‖ ^ 2 := by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
    _ ≤ h ^ 2 * (500 * 4 * (3 * (zetaLowZeroConst + 40)) ^ 2 * (X / h) * (Real.log X) ^ 2) :=
        mul_le_mul_of_nonneg_left hF_L2 (sq_nonneg _)
    _ = 500 * 4 * (3 * (zetaLowZeroConst + 40)) ^ 2 * h * X * (Real.log X) ^ 2 := by
        field_simp [show h ≠ 0 by linarith]

private lemma selberg_high_zero_L2 (hGRH : GRHProp) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {X h δ : ℝ} (hX : 1000 ≤ X) (hqX : (q : ℝ) ≤ X) (hh1 : 1 ≤ h) (hhX : h ≤ X / 100)
    (hδpos : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (Z : Finset ℂ) (hZ : ∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ X ^ 4 ∧ χ.LFunction s = 0) :
    let Z_hi := Z.filter (fun ρ => X / h < |ρ.im|)
    let mult (ρ : ℂ) : ℂ := ((analyticOrderNatAt χ.LFunction ρ : ℕ) : ℂ)
    ∫ y in (X / 8)..(3 * X), ‖∑ ρ ∈ Z_hi, mult ρ * ((y : ℂ) ^ ρ * mellin δ ρ / ρ)‖ ^ 2 ≤
      500 * 36 * (2 * (zetaLowZeroConst + 60)) ^ 2 * h * X * (Real.log X) ^ 2 := by
  intro Z_hi mult
  classical
  have hXpos : 0 < X := by linarith
  have hlogX_ge4 : 4 ≤ Real.log X := by
    have h2 : Real.exp 4 < 100 := by
      have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      calc (Real.exp 1) ^ 4 < (2.72 : ℝ) ^ 4 := pow_lt_pow_left₀ he1 (Real.exp_pos _).le (by omega)
        _ < 100 := by norm_num
    have h3 : 4 < Real.log 100 := by rw [← Real.log_exp 4]; exact Real.log_lt_log (Real.exp_pos 4) h2
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 100) (show (100 : ℝ) ≤ X by linarith)]
  have hmellin_le2 : ∀ ρ ∈ Z, ‖mellin δ ρ‖ ≤ 2 := by
    intro ρ hρ
    have hρZ := (hZ ρ).mp hρ
    have hre : ρ.re = 1 / 2 := hGRH q χ ρ hρZ.1 hρZ.2.1 hρZ.2.2.2
    have hne : ρ ≠ 0 := fun h' => by simp [h'] at hρZ
    refine (norm_mellin_le_exp hδpos hne).trans ?_
    rw [hre, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
    exact (Real.exp_le_exp.mpr (by linarith)).trans exp_half_le_two
  let G (y : ℝ) : ℂ := ∑ ρ ∈ Z_hi, (mult ρ * mellin δ ρ / ρ) * ((y : ℂ) ^ ρ)
  have hG_eq : ∀ y : ℝ, (∑ ρ ∈ Z_hi, mult ρ * ((y : ℂ) ^ ρ * mellin δ ρ / ρ)) = G y := by
    intro y; refine Finset.sum_congr rfl fun ρ _ => by ring
  simp_rw [hG_eq]
  have hG_cont : ContinuousOn G (Set.Icc (X / 8) (3 * X)) := by
    intro y hy
    refine (continuousAt_sum_finset Z_hi _ y fun ρ _ => ?_).continuousWithinAt
    exact continuousAt_const.mul (continuousAt_ofReal_cpow_const (by linarith [hy.1]) ρ)
  have hlog_le : Real.log (X / 8) ≤ Real.log (3 * X) := Real.log_le_log (by linarith) (by linarith)
  have hsub_u :
      ∫ y in (X / 8)..(3 * X), ‖G y‖ ^ 2 ≤
      (3 * X) ^ 2 * ∫ u in Real.log (X / 8)..Real.log (3 * X),
        ‖∑ ρ ∈ Z_hi, (mult ρ * mellin δ ρ / ρ) * Complex.exp (((ρ.im * u : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
    have hG_exp_cont : ContinuousOn (fun y => ‖G y‖ ^ 2) (Real.exp '' Set.uIcc (Real.log (X / 8)) (Real.log (3 * X))) := by
      refine (hG_cont.mono ?_).norm.pow 2
      intro y hy
      rcases hy with ⟨u, hu, rfl⟩
      rw [Set.uIcc_of_le hlog_le] at hu
      exact ⟨by rw [← Real.exp_log (show 0 < X / 8 by linarith)]; exact Real.exp_le_exp.mpr hu.1,
             by rw [← Real.exp_log (show 0 < 3 * X by linarith)]; exact Real.exp_le_exp.mpr hu.2⟩
    have hch := intervalIntegral.integral_comp_mul_deriv'
      (a := Real.log (X / 8)) (b := Real.log (3 * X))
      (f := Real.exp) (f' := Real.exp) (g := fun y => ‖G y‖ ^ 2)
      (fun u _ => Real.hasDerivAt_exp u)
      Real.continuous_exp.continuousOn hG_exp_cont
    rw [Real.exp_log (by linarith), Real.exp_log (by linarith)] at hch
    rw [← hch, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hlog_le ?_ ?_ fun u hu => ?_
    · have hcG : ContinuousOn (fun t => ‖G (Real.exp t)‖ ^ 2) (Set.Icc (Real.log (X / 8)) (Real.log (3 * X))) :=
        (hG_cont.comp Real.continuous_exp.continuousOn (fun t ht =>
          ⟨by rw [← Real.exp_log (show 0 < X / 8 by linarith)]; exact Real.exp_le_exp.mpr ht.1,
           by rw [← Real.exp_log (show 0 < 3 * X by linarith)]; exact Real.exp_le_exp.mpr ht.2⟩)).norm.pow 2
      exact (hcG.mul Real.continuous_exp.continuousOn).intervalIntegrable_of_Icc hlog_le
    · exact ((by fun_prop : Continuous fun u : ℝ =>
        (3 * X) ^ 2 * ‖∑ ρ ∈ Z_hi, (mult ρ * mellin δ ρ / ρ) * Complex.exp (((ρ.im * u : ℝ) : ℂ) * Complex.I)‖ ^ 2).intervalIntegrable _ _)
    · have hG_exp :
          G (Real.exp u) = ((Real.exp (u / 2) : ℝ) : ℂ) *
            ∑ ρ ∈ Z_hi, (mult ρ * mellin δ ρ / ρ) * Complex.exp (((ρ.im * u : ℝ) : ℂ) * Complex.I) := by
        dsimp only [G]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ρ hρ => ?_
        have hρZ := (hZ ρ).mp (Finset.mem_filter.mp hρ).1
        have hre : ρ.re = 1 / 2 := hGRH q χ ρ hρZ.1 hρZ.2.1 hρZ.2.2.2
        have hcp : ((Real.exp u : ℝ) : ℂ) ^ ρ =
            ((Real.exp (u / 2) : ℝ) : ℂ) * Complex.exp (((ρ.im * u : ℝ) : ℂ) * Complex.I) := by
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'),
            ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp, Complex.ofReal_exp, ← Complex.exp_add]
          congr 1; apply Complex.ext <;> simp [hre] <;> ring
        rw [hcp]; ring
      dsimp only [Function.comp_apply]
      rw [mul_comm, hG_exp, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        ← Real.exp_nat_mul, show (2 : ℕ) * (u / 2) = u by push_cast; ring, ← mul_assoc]
      have heu : Real.exp u ≤ 3 * X := by
        rw [← Real.exp_log (show 0 < 3 * X by linarith)]; exact Real.exp_le_exp.mpr hu.2
      exact mul_le_mul_of_nonneg_right (by nlinarith only [heu, Real.exp_pos u]) (sq_nonneg _)
  have hlog_len : Real.log (3 * X) - Real.log (X / 8) ≤ 4 := by
    rw [← Real.log_div (by linarith) (by linarith), show 3 * X / (X / 8) = 24 by field_simp [hXpos.ne']; ring]
    exact log_24_le_4
  let K_hi := Z_hi.image (fun ρ => ⌊ρ.im⌋)
  have hXh100 : (100 : ℝ) ≤ X / h := (le_div_iff₀ (by linarith)).mpr (by linarith)
  have hbin_hi : ∀ k ∈ K_hi,
      (∑ ρ ∈ Z_hi.filter (fun ρ => ⌊ρ.im⌋ = k), ‖mult ρ * mellin δ ρ / ρ‖) ≤
        (2 * (zetaLowZeroConst + 60) * Real.log X) / (k.natAbs : ℝ) ∧
      ⌊X / h⌋₊ - 1 ≤ k.natAbs := by
    intro k hk
    obtain ⟨ρ₀, hρ₀, rfl⟩ := Finset.mem_image.mp hk
    have hρ₀f := Finset.mem_filter.mp hρ₀
    have hρ₀Z := (hZ ρ₀).mp hρ₀f.1
    have hXh_lt : X / h < |ρ₀.im| := hρ₀f.2
    have hk_ge : ⌊X / h⌋₊ - 1 ≤ (⌊ρ₀.im⌋).natAbs := by
      have h1 : (⌊ρ₀.im⌋ : ℝ) ≤ ρ₀.im ∧ ρ₀.im < (⌊ρ₀.im⌋ : ℝ) + 1 := ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
      have h2 : X / h - 1 < |(⌊ρ₀.im⌋ : ℝ)| := by
        rcases le_or_gt 0 ρ₀.im with hp | hn
        · rw [abs_of_nonneg hp] at hXh_lt
          rw [abs_of_nonneg (show 0 ≤ (⌊ρ₀.im⌋ : ℝ) by linarith)]; linarith
        · rw [abs_of_neg hn] at hXh_lt
          rw [abs_of_nonpos (show (⌊ρ₀.im⌋ : ℝ) ≤ 0 by linarith)]; linarith
      have h3 : |(⌊ρ₀.im⌋ : ℝ)| = ((⌊ρ₀.im⌋).natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      have h4 : (⌊X / h⌋₊ : ℝ) ≤ X / h := Nat.floor_le (by positivity)
      by_contra hlt
      have hnat : (⌊ρ₀.im⌋).natAbs + 1 ≤ ⌊X / h⌋₊ - 1 := by omega
      have hfl1 : 1 ≤ ⌊X / h⌋₊ := Nat.le_floor (by linarith)
      have hsub_cast : ((⌊X / h⌋₊ - 1 : ℕ) : ℝ) = (⌊X / h⌋₊ : ℝ) - 1 := by
        rw [Nat.cast_sub hfl1, Nat.cast_one]
      have hcast : ((⌊ρ₀.im⌋).natAbs : ℝ) + 1 ≤ ((⌊X / h⌋₊ - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith only [h2, h3, h4, hsub_cast, hcast]
    refine ⟨?_, hk_ge⟩
    have hk_pos : (2 : ℝ) ≤ ((⌊ρ₀.im⌋).natAbs : ℝ) := by
      have hfl100 : 100 ≤ ⌊X / h⌋₊ := Nat.le_floor hXh100
      exact_mod_cast (show 2 ≤ (⌊ρ₀.im⌋).natAbs by omega)
    have hsum_bd :
        ∑ ρ ∈ Z_hi.filter (fun ρ => ⌊ρ.im⌋ = ⌊ρ₀.im⌋), ‖mult ρ * mellin δ ρ / ρ‖ ≤
        (2 / (((⌊ρ₀.im⌋).natAbs : ℝ) - 1)) *
          ((∑ ρ ∈ Z_hi.filter (fun ρ => ⌊ρ.im⌋ = ⌊ρ₀.im⌋), analyticOrderNatAt χ.LFunction ρ : ℕ) : ℝ) := by
      rw [Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun ρ hρ => ?_
      have hρf := Finset.mem_filter.mp hρ
      have hρZ := (Finset.mem_filter.mp hρf.1).1
      rw [norm_div, norm_mul, Complex.norm_natCast]
      have h2 := hmellin_le2 ρ hρZ
      have hρ_im_ge : ((⌊ρ₀.im⌋).natAbs : ℝ) - 1 ≤ ‖ρ‖ := by
        have h1 : (⌊ρ₀.im⌋ : ℝ) ≤ ρ.im ∧ ρ.im < (⌊ρ₀.im⌋ : ℝ) + 1 := by
          rw [← hρf.2]; exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
        have h3 : |(⌊ρ₀.im⌋ : ℝ)| = ((⌊ρ₀.im⌋).natAbs : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        have h4 : ((⌊ρ₀.im⌋).natAbs : ℝ) - 1 ≤ |ρ.im| := by
          rw [← h3]
          rcases le_or_gt 0 (⌊ρ₀.im⌋ : ℝ) with hp | hn
          · rw [abs_of_nonneg hp, abs_of_nonneg (by linarith)]; linarith
          · rw [abs_of_neg hn]; linarith [neg_le_abs ρ.im]
        exact h4.trans (Complex.abs_im_le_norm ρ)
      have hden_pos : 0 < ((⌊ρ₀.im⌋).natAbs : ℝ) - 1 := by linarith
      calc (analyticOrderNatAt χ.LFunction ρ : ℝ) * ‖mellin δ ρ‖ / ‖ρ‖
          ≤ (analyticOrderNatAt χ.LFunction ρ : ℝ) * 2 / (((⌊ρ₀.im⌋).natAbs : ℝ) - 1) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)) hden_pos hρ_im_ge
        _ = _ := by ring
    have hcnt : ((∑ ρ ∈ Z_hi.filter (fun ρ => ⌊ρ.im⌋ = ⌊ρ₀.im⌋), analyticOrderNatAt χ.LFunction ρ : ℕ) : ℝ) ≤
        zetaLowZeroConst + 5 * Real.log (96 * (q : ℝ) * (|((⌊ρ₀.im⌋ : ℤ) : ℝ) + 1 / 2| + 3)) := by
      refine primitive_unit_zero_count_all χ hχ ((⌊ρ₀.im⌋ : ℝ) + 1 / 2) _ fun z hz => ?_
      have hzf := Finset.mem_filter.mp hz
      have hzZ := (hZ z).mp (Finset.mem_filter.mp hzf.1).1
      have hre : z.re = 1 / 2 := hGRH q χ z hzZ.1 hzZ.2.1 hzZ.2.2.2
      have h1 : ((⌊ρ₀.im⌋ : ℤ) : ℝ) ≤ z.im := by rw [← hzf.2]; exact Int.floor_le _
      have h2 : z.im < ((⌊ρ₀.im⌋ : ℤ) : ℝ) + 1 := by rw [← hzf.2]; exact Int.lt_floor_add_one _
      exact ⟨hre, abs_le.mpr ⟨by linarith, by linarith⟩, hzZ.2.2.2⟩
    have harg : 96 * (q : ℝ) * (|((⌊ρ₀.im⌋ : ℤ) : ℝ) + 1 / 2| + 3) ≤ X ^ 6 := by
      have h1 : (⌊ρ₀.im⌋ : ℝ) ≤ ρ₀.im ∧ ρ₀.im < (⌊ρ₀.im⌋ : ℝ) + 1 := ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
      have h3 := abs_le.mp hρ₀Z.2.2.1
      have hk_abs : |((⌊ρ₀.im⌋ : ℤ) : ℝ) + 1 / 2| ≤ X ^ 4 + 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hqnn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      have hX2 : 1000 * X ≤ X ^ 2 := by nlinarith only [hX]
      have hX4 : 1 ≤ X ^ 4 := by
        have hXsq : 1 ≤ X ^ 2 := by nlinarith only [hX]
        nlinarith only [hXsq]
      have h100 : 96 * X * (X ^ 4 + 5) ≤ X ^ 6 := by
        have hX6 : X ^ 6 = X ^ 2 * X ^ 4 := by ring
        rw [hX6]; nlinarith only [hX, hX2, hX4]
      nlinarith only [hk_abs, hqnn, hqX, h100, hX4]
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have hlog_arg : Real.log (96 * (q : ℝ) * (|((⌊ρ₀.im⌋ : ℤ) : ℝ) + 1 / 2| + 3)) ≤ 6 * Real.log X := by
      calc _ ≤ Real.log (X ^ 6) := Real.log_le_log (by positivity) harg
        _ = 6 * Real.log X := by rw [Real.log_pow]; norm_num
    have h2over : 2 / (((⌊ρ₀.im⌋).natAbs : ℝ) - 1) ≤ 4 / ((⌊ρ₀.im⌋).natAbs : ℝ) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    have hcnt_le : ((∑ ρ ∈ Z_hi.filter (fun ρ => ⌊ρ.im⌋ = ⌊ρ₀.im⌋), analyticOrderNatAt χ.LFunction ρ : ℕ) : ℝ) ≤
        (zetaLowZeroConst + 60) / 2 * Real.log X := by
      have hz0 := zetaLowZeroConst_nonneg
      nlinarith only [hcnt, hlog_arg, hlogX_ge4, hz0]
    calc _ ≤ (4 / ((⌊ρ₀.im⌋).natAbs : ℝ)) * ((zetaLowZeroConst + 60) / 2 * Real.log X) :=
          hsum_bd.trans (mul_le_mul h2over hcnt_le (Nat.cast_nonneg _) (by positivity))
      _ = (2 * (zetaLowZeroConst + 60) * Real.log X) / ((⌊ρ₀.im⌋).natAbs : ℝ) := by ring
  let m₀ := ⌊X / h⌋₊ - 1
  have hm₀_ge : 50 ≤ m₀ := by have : 100 ≤ ⌊X / h⌋₊ := Nat.le_floor hXh100; dsimp [m₀]; omega
  let M_hi := K_hi.sup Int.natAbs + 1
  have hinv_sq_sum : ∑ k ∈ K_hi, (1 : ℝ) / ((k.natAbs : ℝ) ^ 2) ≤ 4 * (h / X) := by
    let Kp := K_hi.filter (fun k => 0 ≤ k)
    let Km := K_hi.filter (fun k => k < 0)
    have hdisj : Disjoint Kp Km := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hunion : K_hi = Kp ∪ Km := by
      ext k; simp only [Kp, Km, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hk; rcases le_or_gt 0 k with h | h
        · exact Or.inl ⟨hk, h⟩
        · exact Or.inr ⟨hk, h⟩
      · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
    have hpart : ∀ S : Finset ℤ, (S = Kp ∨ S = Km) →
        ∑ k ∈ S, (1 : ℝ) / ((k.natAbs : ℝ) ^ 2) ≤ ∑ m ∈ Finset.Icc m₀ M_hi, (1 : ℝ) / ((m : ℝ) ^ 2) := by
      intro S hS
      calc ∑ k ∈ S, (1 : ℝ) / ((k.natAbs : ℝ) ^ 2)
          = ∑ m ∈ S.image Int.natAbs, (1 : ℝ) / ((m : ℝ) ^ 2) := by
            symm
            refine Finset.sum_image fun a ha b hb hab => ?_
            rcases hS with rfl | rfl
            · have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2; omega
            · have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2; omega
        _ ≤ ∑ m ∈ Finset.Icc m₀ M_hi, (1 : ℝ) / ((m : ℝ) ^ 2) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) (fun _ _ _ => by positivity)
            obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
            have hkK : k ∈ K_hi := by rcases hS with rfl | rfl <;> exact (Finset.mem_filter.mp hk).1
            exact Finset.mem_Icc.mpr ⟨(hbin_hi k hkK).2, (Finset.le_sup (f := Int.natAbs) hkK).trans (Nat.le_succ _)⟩
    have htele := telescoping_inv_sq_sum m₀ M_hi (by omega)
    have hm₀_bd : 1 / ((m₀ : ℝ) - 1) ≤ 2 * (h / X) := by
      have hfl_gt : X / h - 1 < (⌊X / h⌋₊ : ℝ) := Nat.sub_one_lt_floor (X / h)
      have hfl1 : 1 ≤ ⌊X / h⌋₊ := Nat.le_floor (by linarith)
      have hm₀_cast : (m₀ : ℝ) = (⌊X / h⌋₊ : ℝ) - 1 := by dsimp [m₀]; rw [Nat.cast_sub hfl1, Nat.cast_one]
      have hhalf : X / (2 * h) ≤ (m₀ : ℝ) - 1 := by
        have h3 : (3 : ℝ) ≤ X / (2 * h) := (le_div_iff₀ (by positivity)).mpr (by linarith)
        linarith only [hfl_gt, hm₀_cast, h3, show X / (2 * h) = X / h - X / (2 * h) by ring]
      rw [div_le_iff₀ (by linarith only [hhalf, show 0 < X / (2 * h) by positivity])]
      calc (1 : ℝ) = (2 * (h / X)) * (X / (2 * h)) := by field_simp [hXpos.ne', show h ≠ 0 by linarith]
        _ ≤ (2 * (h / X)) * ((m₀ : ℝ) - 1) := mul_le_mul_of_nonneg_left hhalf (by positivity)
    rw [hunion, Finset.sum_union hdisj]
    linarith only [hpart Kp (Or.inl rfl), hpart Km (Or.inr rfl), htele, hm₀_bd]
  have htail_sum :
      ∑ k ∈ K_hi, (∑ ρ ∈ Z_hi.filter (fun ρ => ⌊ρ.im⌋ = k), ‖mult ρ * mellin δ ρ / ρ‖) ^ 2 ≤
        4 * (2 * (zetaLowZeroConst + 60) * Real.log X) ^ 2 * (h / X) := by
    calc ∑ k ∈ K_hi, (∑ ρ ∈ Z_hi.filter (fun ρ => ⌊ρ.im⌋ = k), ‖mult ρ * mellin δ ρ / ρ‖) ^ 2
        ≤ ∑ k ∈ K_hi, ((2 * (zetaLowZeroConst + 60) * Real.log X) / (k.natAbs : ℝ)) ^ 2 :=
          Finset.sum_le_sum fun k hk =>
            pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) (hbin_hi k hk).1 2
      _ = (2 * (zetaLowZeroConst + 60) * Real.log X) ^ 2 * ∑ k ∈ K_hi, (1 : ℝ) / ((k.natAbs : ℝ) ^ 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (2 * (zetaLowZeroConst + 60) * Real.log X) ^ 2 * (4 * (h / X)) :=
          mul_le_mul_of_nonneg_left hinv_sq_sum (sq_nonneg _)
      _ = _ := by ring
  calc ∫ y in (X / 8)..(3 * X), ‖G y‖ ^ 2
      ≤ (3 * X) ^ 2 * (500 * (4 * (2 * (zetaLowZeroConst + 60) * Real.log X) ^ 2 * (h / X))) :=
        hsub_u.trans (mul_le_mul_of_nonneg_left
          ((gaussian_exp_sum_L2_bound Z_hi (fun ρ => mult ρ * mellin δ ρ / ρ) _ _ hlog_le hlog_len).trans
            (mul_le_mul_of_nonneg_left htail_sum (by norm_num))) (sq_nonneg _))
    _ = 500 * 36 * (2 * (zetaLowZeroConst + 60)) ^ 2 * h * X * (Real.log X) ^ 2 := by
        field_simp [hXpos.ne']; ring

private lemma selberg_pointwise_decomp (hGRH : GRHProp) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {X h x : ℝ} (hX : 1000 ≤ X) (hqX : (q : ℝ) ≤ X) (hh1 : 1 ≤ h) (hhX : h ≤ X / 100)
    (hx : x ∈ Set.Icc (X / 8) (2 * X))
    (Z : Finset ℂ) (hZ : ∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ X ^ 4 ∧ χ.LFunction s = 0) :
    let δ : ℝ := 1 / (100 * X)
    let Z_lo := Z.filter (fun ρ => |ρ.im| ≤ X / h)
    let Z_hi := Z.filter (fun ρ => X / h < |ρ.im|)
    let mult (ρ : ℂ) : ℂ := ((analyticOrderNatAt χ.LFunction ρ : ℕ) : ℂ)
    let S_sharp : ℂ := ∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊,
      if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) else 0
    let S_lo : ℂ := ∑ ρ ∈ Z_lo, mult ρ * ((((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) * mellin δ ρ / ρ)
    let S_hi1 : ℂ := ∑ ρ ∈ Z_hi, mult ρ * (((x + h : ℝ) : ℂ) ^ ρ * mellin δ ρ / ρ)
    let S_hi2 : ℂ := ∑ ρ ∈ Z_hi, mult ρ * ((x : ℂ) ^ ρ * mellin δ ρ / ρ)
    ‖S_sharp - (if q = 1 then (h : ℂ) else 0)‖ ^ 2 ≤
      4 * (120 * Real.log X) ^ 2 + 4 * ‖S_lo‖ ^ 2 + 4 * ‖S_hi1‖ ^ 2 + 4 * ‖S_hi2‖ ^ 2 := by
  intro δ Z_lo Z_hi mult S_sharp S_lo S_hi1 S_hi2
  classical
  have hXpos : 0 < X := by linarith
  have hlogX_ge4 : 4 ≤ Real.log X := by
    have h2 : Real.exp 4 < 100 := by
      have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      calc (Real.exp 1) ^ 4 < (2.72 : ℝ) ^ 4 := pow_lt_pow_left₀ he1 (Real.exp_pos _).le (by omega)
        _ < 100 := by norm_num
    have h3 : 4 < Real.log 100 := by rw [← Real.log_exp 4]; exact Real.log_lt_log (Real.exp_pos 4) h2
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 100) (show (100 : ℝ) ≤ X by linarith)]
  have hlogX_pos : 0 < Real.log X := by linarith
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  have hδ4 : δ ≤ 1 / 4 := by dsimp [δ]; rw [div_le_iff₀ (by positivity)]; linarith
  have hT2 : 2 ≤ X ^ 4 := by
    have hX2 : 2 ≤ X ^ 2 := by nlinarith only [hX]
    nlinarith only [hX2]
  have hx4 : 4 ≤ x := by linarith [hx.1]
  have hxh : x + h ≤ 3 * X := by linarith [hx.2]
  have hhx : h ≤ x := by linarith [hx.1]
  obtain ⟨Z', hZ', hexp⟩ := smoothed_diff_explicit_formula hGRH χ hχ hx4 (by linarith) hhx hδpos hδ4 hT2
  have hZ_eq : Z' = Z := by ext s; rw [hZ', hZ]
  rw [hZ_eq] at hexp
  have hsharp := norm_mangoldtSum_diff_sub_sharp_le χ (by linarith) hx4 (by linarith) hxh rfl
  have hZ_split :
      (∑ ρ ∈ Z, mult ρ * ((((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) * mellin δ ρ / ρ)) =
      S_lo + S_hi1 - S_hi2 := by
    have hnot : Z_hi = Z.filter (fun ρ => ¬ |ρ.im| ≤ X / h) := by ext ρ; simp [Z_hi, not_le]
    rw [← Finset.sum_filter_add_sum_filter_not Z (fun ρ => |ρ.im| ≤ X / h), ← hnot]
    dsimp only [S_lo, S_hi1, S_hi2]
    rw [add_sub_assoc]; congr 1
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ρ _ => by ring
  have hm1_err : ‖(if q = 1 then (h : ℂ) * mellin δ 1 else 0) - (if q = 1 then (h : ℂ) else 0)‖ ≤ 1 := by
    split_ifs
    · rw [show (h : ℂ) * mellin δ 1 - (h : ℂ) = (h : ℂ) * (mellin δ 1 - 1) by ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      calc h * ‖mellin δ 1 - 1‖ ≤ h * (2 * δ) := mul_le_mul_of_nonneg_left (norm_mellin_one_sub_one_le hδpos hδ4) (by linarith)
        _ ≤ 1 := by dsimp [δ]; field_simp [hXpos.ne']; linarith
    · simp
  have herr_scalar :
      6 * Real.log (4 * X) + 1 +
        (5 * (Real.log (x + h) + δ - 1 / 8) +
         (8 * Real.sqrt (x + h) * Real.exp (δ / 2) / δ ^ 2) *
           (8 * (Real.log ((q : ℝ) * X ^ 4) + 6) / (X ^ 4) ^ 2)) ≤ 120 * Real.log X := by
    have hlog4 : Real.log (4 * X) ≤ 2 * Real.log X := by
      rw [Real.log_mul (by norm_num) hXpos.ne']
      linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 4) (show (4 : ℝ) ≤ X by linarith)]
    have hlogxh : Real.log (x + h) ≤ 2 * Real.log X := (Real.log_le_log (by linarith) (by linarith)).trans hlog4
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have hlogqT : Real.log ((q : ℝ) * X ^ 4) ≤ 5 * Real.log X := by
      have hqT : (q : ℝ) * X ^ 4 ≤ X ^ 5 := by rw [show X ^ 5 = X * X ^ 4 by ring]; exact mul_le_mul_of_nonneg_right hqX (by positivity)
      calc Real.log ((q : ℝ) * X ^ 4) ≤ Real.log (X ^ 5) := Real.log_le_log (by positivity) hqT
        _ = 5 * Real.log X := by rw [Real.log_pow]; norm_num
    have hexpd : Real.exp (δ / 2) ≤ 2 := (Real.exp_le_exp.mpr (by linarith)).trans exp_half_le_two
    have hsqxh : Real.sqrt (x + h) ≤ 2 * Real.sqrt X := by
      calc Real.sqrt (x + h) ≤ Real.sqrt (4 * X) := Real.sqrt_le_sqrt (by linarith)
        _ = 2 * Real.sqrt X := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
    have htail :
        (8 * Real.sqrt (x + h) * Real.exp (δ / 2) / δ ^ 2) *
          (8 * (Real.log ((q : ℝ) * X ^ 4) + 6) / (X ^ 4) ^ 2) ≤ 10 * Real.log X := by
      have hnum1 : 8 * Real.sqrt (x + h) * Real.exp (δ / 2) / δ ^ 2 ≤ 320000 * X ^ 2 * Real.sqrt X := by
        dsimp [δ]
        rw [div_pow, one_pow, div_div_eq_mul_div, div_one, mul_pow]
        have h1 : 8 * Real.sqrt (x + h) * Real.exp (δ / 2) ≤ 32 * Real.sqrt X := by
          nlinarith only [hsqxh, hexpd, Real.sqrt_nonneg X, Real.exp_pos (δ / 2)]
        have h2 : (100 : ℝ) ^ 2 = 10000 := by norm_num
        nlinarith only [h1, h2, sq_nonneg X, Real.sqrt_nonneg X]
      have hnum2 : 8 * (Real.log ((q : ℝ) * X ^ 4) + 6) / (X ^ 4) ^ 2 ≤ 80 * Real.log X / X ^ 8 := by
        rw [← pow_mul]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      have hlogqT_nn : 0 ≤ Real.log ((q : ℝ) * X ^ 4) := Real.log_nonneg (by nlinarith only [hq1, hT2])
      have hprod := mul_le_mul hnum1 hnum2 (div_nonneg (by linarith) (by positivity)) (by positivity)
      have hX5 : 320000 * 80 * Real.sqrt X ≤ 10 * X ^ 6 := by
        have hsqX : Real.sqrt X ≤ X := by nlinarith only [Real.sq_sqrt hXpos.le, hX]
        have hX2 : 1000 * X ≤ X ^ 2 := by nlinarith only [hX]
        have hX3 : 1000 * X ^ 2 ≤ X ^ 3 := by nlinarith only [hX, sq_nonneg X]
        have hX6 : X ^ 6 = X ^ 3 * X ^ 3 := by ring
        rw [hX6]
        nlinarith only [hsqX, hX, hX2, hX3]
      calc _ ≤ (320000 * X ^ 2 * Real.sqrt X) * (80 * Real.log X / X ^ 8) := hprod
        _ = (320000 * 80 * Real.sqrt X) / X ^ 6 * Real.log X := by field_simp [hXpos.ne']
        _ ≤ 10 * Real.log X := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr hX5) hlogX_pos.le
    linarith only [hlog4, hlogxh, htail, hδ4, hlogX_ge4]
  have htri : ‖S_sharp - (if q = 1 then (h : ℂ) else 0)‖ ≤ 120 * Real.log X + ‖S_lo‖ + ‖S_hi1‖ + ‖S_hi2‖ := by
    let H := difference (Real.log (x + h)) δ (Real.log x) δ
    have hid :
        S_sharp - (if q = 1 then (h : ℂ) else 0) =
        -(mangoldtSum χ H - S_sharp) +
        (mangoldtSum χ H - ((if q = 1 then (h : ℂ) * mellin δ 1 else 0) - (S_lo + S_hi1 - S_hi2))) +
        ((if q = 1 then (h : ℂ) * mellin δ 1 else 0) - (if q = 1 then (h : ℂ) else 0)) -
        S_lo - S_hi1 + S_hi2 := by ring
    rw [hid]
    have h1 := norm_add_le
      (-(mangoldtSum χ H - S_sharp) +
        (mangoldtSum χ H - ((if q = 1 then (h : ℂ) * mellin δ 1 else 0) - (S_lo + S_hi1 - S_hi2))) +
        ((if q = 1 then (h : ℂ) * mellin δ 1 else 0) - (if q = 1 then (h : ℂ) else 0)) -
        S_lo - S_hi1) S_hi2
    have h2 := norm_sub_le
      (-(mangoldtSum χ H - S_sharp) +
        (mangoldtSum χ H - ((if q = 1 then (h : ℂ) * mellin δ 1 else 0) - (S_lo + S_hi1 - S_hi2))) +
        ((if q = 1 then (h : ℂ) * mellin δ 1 else 0) - (if q = 1 then (h : ℂ) else 0)) - S_lo) S_hi1
    have h3 := norm_sub_le
      (-(mangoldtSum χ H - S_sharp) +
        (mangoldtSum χ H - ((if q = 1 then (h : ℂ) * mellin δ 1 else 0) - (S_lo + S_hi1 - S_hi2))) +
        ((if q = 1 then (h : ℂ) * mellin δ 1 else 0) - (if q = 1 then (h : ℂ) else 0))) S_lo
    have h4 := norm_add_le
      (-(mangoldtSum χ H - S_sharp) +
        (mangoldtSum χ H - ((if q = 1 then (h : ℂ) * mellin δ 1 else 0) - (S_lo + S_hi1 - S_hi2))))
      ((if q = 1 then (h : ℂ) * mellin δ 1 else 0) - (if q = 1 then (h : ℂ) else 0))
    have h5 := norm_add_le
      (-(mangoldtSum χ H - S_sharp))
      (mangoldtSum χ H - ((if q = 1 then (h : ℂ) * mellin δ 1 else 0) - (S_lo + S_hi1 - S_hi2)))
    rw [norm_neg] at h5
    rw [hZ_split] at hexp
    linarith only [h1, h2, h3, h4, h5, hsharp, hexp, hm1_err, herr_scalar]
  have h4sq : ∀ a b c d : ℝ, (a + b + c + d) ^ 2 ≤ 4 * a ^ 2 + 4 * b ^ 2 + 4 * c ^ 2 + 4 * d ^ 2 := fun a b c d => by
    nlinarith only [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
                    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (h4sq _ _ _ _)

private lemma intervalIntegrable_S_sharp {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {X h : ℝ} (hh : 0 ≤ h) :
    let S_sharp (x : ℝ) : ℂ :=
      ∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊,
        if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then
          (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) else 0
    IntervalIntegrable (fun x => ‖S_sharp x - (if q = 1 then (h : ℂ) else 0)‖ ^ 2) volume (X / 8) (2 * X) := by
  intro S_sharp
  have hmeas : Measurable S_sharp := Finset.measurable_sum _ fun n _ =>
    Measurable.ite ((measurableSet_lt measurable_id measurable_const).inter
      (measurableSet_le measurable_const (measurable_id.add measurable_const))) measurable_const measurable_const
  have hbdd : ∀ x : ℝ,
      ‖‖S_sharp x - (if q = 1 then (h : ℂ) else 0)‖ ^ 2‖ ≤
        ((∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊, ArithmeticFunction.vonMangoldt n) + h) ^ 2 := by
    intro x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
    apply add_le_add
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
      split_ifs
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact (mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ _) ArithmeticFunction.vonMangoldt_nonneg).trans_eq (one_mul _)
      · rw [norm_zero]; exact ArithmeticFunction.vonMangoldt_nonneg
    · split_ifs
      · rw [Complex.norm_real, Real.norm_of_nonneg hh]
      · rw [norm_zero]; exact hh
  exact (intervalIntegrable_const (c := ((∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊, ArithmeticFunction.vonMangoldt n) + h) ^ 2)).mono_fun'
    ((hmeas.sub measurable_const).norm.pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall hbdd)

private lemma continuousOn_zero_hi_sum (Z : Finset ℂ) (c : ℂ → ℂ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun y : ℝ => ‖∑ ρ ∈ Z, c ρ * ((y : ℂ) ^ ρ)‖ ^ 2) (Set.Icc a b) := by
  refine (ContinuousOn.norm ?_).pow 2
  intro y hy
  refine (continuousAt_sum_finset Z _ y fun ρ _ => ?_).continuousWithinAt
  exact continuousAt_const.mul (continuousAt_ofReal_cpow_const (by linarith [hy.1]) ρ)

theorem selberg_primitive_mean_square (hGRH : GRHProp) :
    ∃ C_S : ℝ, 0 < C_S ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ (X h : ℝ), 1000 ≤ X → (q : ℝ) ≤ X → 1 ≤ h → h ≤ X / 100 →
      let S_sharp (x : ℝ) : ℂ :=
        ∑ n ∈ Finset.Icc 1 ⌊4 * X⌋₊,
          if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then
            (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) else 0
      ∫ x in (X / 8)..(2 * X), ‖S_sharp x - (if q = 1 then (h : ℂ) else 0)‖ ^ 2 ≤
        C_S * h * X * (Real.log X) ^ 2 := by
  have hz0_pos : 0 < zetaLowZeroConst + 100 := by linarith [zetaLowZeroConst_nonneg]
  refine ⟨10 ^ 8 * (zetaLowZeroConst + 100) ^ 2, by positivity, ?_⟩
  intro q _ χ hχ X h hX hqX hh1 hhX S_sharp
  classical
  have hXpos : 0 < X := by linarith
  set δ : ℝ := 1 / (100 * X)
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  have hδ4 : δ ≤ 1 / 4 := by dsimp [δ]; rw [div_le_iff₀ (by positivity)]; linarith
  obtain ⟨Z, hZ⟩ := exists_nontrivial_character_zero_finset χ (X ^ 4)
  let Z_lo := Z.filter (fun ρ => |ρ.im| ≤ X / h)
  let Z_hi := Z.filter (fun ρ => X / h < |ρ.im|)
  let mult (ρ : ℂ) : ℂ := ((analyticOrderNatAt χ.LFunction ρ : ℕ) : ℂ)
  let c_z (ρ : ℂ) : ℂ := mult ρ * mellin δ ρ / ρ
  let S_lo (x : ℝ) : ℂ := ∑ ρ ∈ Z_lo, mult ρ * ((((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) * mellin δ ρ / ρ)
  let S_hi1 (x : ℝ) : ℂ := ∑ ρ ∈ Z_hi, mult ρ * (((x + h : ℝ) : ℂ) ^ ρ * mellin δ ρ / ρ)
  let S_hi2 (x : ℝ) : ℂ := ∑ ρ ∈ Z_hi, mult ρ * ((x : ℂ) ^ ρ * mellin δ ρ / ρ)
  have hpt_err : ∀ x ∈ Set.Icc (X / 8) (2 * X),
      ‖S_sharp x - (if q = 1 then (h : ℂ) else 0)‖ ^ 2 ≤
        4 * (120 * Real.log X) ^ 2 + 4 * ‖S_lo x‖ ^ 2 + 4 * ‖S_hi1 x‖ ^ 2 + 4 * ‖S_hi2 x‖ ^ 2 :=
    fun x hx => selberg_pointwise_decomp hGRH χ hχ hX hqX hh1 hhX hx Z hZ
  have hS_lo_int := selberg_low_zero_L2 hGRH χ hχ hX hqX hh1 hhX hδpos hδ4 Z hZ
  have hS_hi_L2 := selberg_high_zero_L2 hGRH χ hχ hX hqX hh1 hhX hδpos hδ4 Z hZ
  have hG_eq : (fun y : ℝ => ‖∑ ρ ∈ Z_hi, mult ρ * ((y : ℂ) ^ ρ * mellin δ ρ / ρ)‖ ^ 2) =
      (fun y : ℝ => ‖∑ ρ ∈ Z_hi, c_z ρ * ((y : ℂ) ^ ρ)‖ ^ 2) := by
    ext y; apply congrArg (fun z : ℂ => ‖z‖ ^ 2)
    exact Finset.sum_congr rfl fun ρ _ => by dsimp only [c_z]; ring
  have hG_cont : ContinuousOn (fun y : ℝ => ‖∑ ρ ∈ Z_hi, mult ρ * ((y : ℂ) ^ ρ * mellin δ ρ / ρ)‖ ^ 2) (Set.Icc (X / 8) (3 * X)) := by
    rw [hG_eq]; exact continuousOn_zero_hi_sum Z_hi c_z (by linarith)
  have hS_hi1_int : ∫ x in (X / 8)..(2 * X), ‖S_hi1 x‖ ^ 2 ≤
      500 * 36 * (2 * (zetaLowZeroConst + 60)) ^ 2 * h * X * (Real.log X) ^ 2 := by
    have hcomp : ∫ x in (X / 8)..(2 * X), ‖S_hi1 x‖ ^ 2 =
        ∫ y in (X / 8 + h)..(2 * X + h), ‖∑ ρ ∈ Z_hi, mult ρ * ((y : ℂ) ^ ρ * mellin δ ρ / ρ)‖ ^ 2 :=
      intervalIntegral.integral_comp_add_right (fun y => ‖∑ ρ ∈ Z_hi, mult ρ * ((y : ℂ) ^ ρ * mellin δ ρ / ρ)‖ ^ 2) h
    rw [hcomp]
    exact (intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hG_cont.intervalIntegrable_of_Icc (by linarith))).trans hS_hi_L2
  have hS_hi2_int : ∫ x in (X / 8)..(2 * X), ‖S_hi2 x‖ ^ 2 ≤
      500 * 36 * (2 * (zetaLowZeroConst + 60)) ^ 2 * h * X * (Real.log X) ^ 2 :=
    (intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hG_cont.intervalIntegrable_of_Icc (by linarith))).trans hS_hi_L2
  have hS_sharp_int : IntervalIntegrable (fun x => ‖S_sharp x - (if q = 1 then (h : ℂ) else 0)‖ ^ 2) volume (X / 8) (2 * X) :=
    intervalIntegrable_S_sharp χ (by linarith)
  have hS_lo_intg : IntervalIntegrable (fun x => ‖S_lo x‖ ^ 2) volume (X / 8) (2 * X) := by
    have hEq : (fun x : ℝ => ‖S_lo x‖ ^ 2) =
        (fun x : ℝ => ‖∑ ρ ∈ Z_lo, c_z ρ * ((((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ))‖ ^ 2) := by
      ext x; apply congrArg (fun z : ℂ => ‖z‖ ^ 2)
      exact Finset.sum_congr rfl fun ρ _ => by dsimp only [c_z]; ring
    rw [hEq]
    exact (continuousOn_zero_diff_sum Z_lo c_z (by linarith) (by linarith)).intervalIntegrable_of_Icc (by linarith)
  have hS_hi1_intg : IntervalIntegrable (fun x => ‖S_hi1 x‖ ^ 2) volume (X / 8) (2 * X) :=
    (hG_cont.comp (by fun_prop : Continuous fun x : ℝ => x + h).continuousOn
      (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2, hhX]⟩)).intervalIntegrable_of_Icc (by linarith)
  have hS_hi2_intg : IntervalIntegrable (fun x => ‖S_hi2 x‖ ^ 2) volume (X / 8) (2 * X) :=
    (hG_cont.mono (fun x (hx : x ∈ Set.Icc (X / 8) (2 * X)) => ⟨hx.1, by linarith [hx.2]⟩)).intervalIntegrable_of_Icc (by linarith)
  have hmono := intervalIntegral.integral_mono_on (by linarith : X / 8 ≤ 2 * X) hS_sharp_int
    (((intervalIntegrable_const.add (hS_lo_intg.const_mul 4)).add (hS_hi1_intg.const_mul 4)).add (hS_hi2_intg.const_mul 4))
    hpt_err
  rw [intervalIntegral.integral_add ((intervalIntegrable_const.add (hS_lo_intg.const_mul 4)).add (hS_hi1_intg.const_mul 4)) (hS_hi2_intg.const_mul 4),
    intervalIntegral.integral_add (intervalIntegrable_const.add (hS_lo_intg.const_mul 4)) (hS_hi1_intg.const_mul 4),
    intervalIntegral.integral_add intervalIntegrable_const (hS_lo_intg.const_mul 4),
    intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  have hconst_term : (2 * X - X / 8) * (4 * (120 * Real.log X) ^ 2) ≤ 200000 * h * X * (Real.log X) ^ 2 := by
    have h1 : (2 * X - X / 8) * (4 * (120 * Real.log X) ^ 2) = 108000 * X * (Real.log X) ^ 2 := by ring
    have hnn : 0 ≤ X * (Real.log X) ^ 2 := by positivity
    rw [h1]
    nlinarith only [hh1, hnn]
  have hz0 := zetaLowZeroConst_nonneg
  have hfinal_c :
      200000 + 4 * (500 * 4 * (3 * (zetaLowZeroConst + 40)) ^ 2) +
      8 * (500 * 36 * (2 * (zetaLowZeroConst + 60)) ^ 2) ≤
      10 ^ 8 * (zetaLowZeroConst + 100) ^ 2 := by nlinarith only [hz0]
  have hsum_all :
      ∫ x in (X / 8)..(2 * X), ‖S_sharp x - (if q = 1 then (h : ℂ) else 0)‖ ^ 2 ≤
      (200000 + 4 * (500 * 4 * (3 * (zetaLowZeroConst + 40)) ^ 2) +
        8 * (500 * 36 * (2 * (zetaLowZeroConst + 60)) ^ 2)) * (h * X * (Real.log X) ^ 2) := by
    linarith only [hmono, hconst_term, hS_lo_int, hS_hi1_int, hS_hi2_int]
  exact (hsum_all.trans (mul_le_mul_of_nonneg_right hfinal_c (by positivity))).trans_eq (by ring)

end Q311SingleN2sSelberg

end

end
